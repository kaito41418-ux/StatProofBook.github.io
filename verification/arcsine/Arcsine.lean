import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

open Real Set MeasureTheory

namespace Arcsine

/-- Mathlib extends the square root by zero on negative inputs and arcsine
by π/2 above one, so this expression also gives the two constant tails. -/
noncomputable def cdf (a b x : ℝ) : ℝ := (2 / π) * arcsin (√((x - a) / (b - a)))

/-- The version of the density that vanishes at both endpoints. -/
noncomputable def density (a b x : ℝ) : ℝ :=
  if a < x ∧ x < b then 1 / (π * √((x - a) * (b - x))) else 0

theorem density_nonneg (a b x : ℝ) : 0 ≤ density a b x := by
  unfold density
  split <;> positivity

theorem cdf_continuous (a b : ℝ) : Continuous (cdf a b) := by
  unfold cdf
  fun_prop

theorem cdf_left {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : cdf a b x = 0 := by
  simp [cdf, sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr hab.le))]

theorem cdf_right {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : cdf a b x = 1 := by
  have h : 1 ≤ (x-a)/(b-a) := (one_le_div₀ (sub_pos.mpr hab)).2 (by linarith)
  have hs : 1 ≤ √((x-a)/(b-a)) := by simpa using sqrt_le_sqrt h
  rw [cdf, arcsin_of_one_le hs]
  field_simp [pi_ne_zero]

theorem hasDerivAt_cdf {a b x : ℝ} (ha : a < x) (hb : x < b) :
    HasDerivAt (cdf a b) (density a b x) x := by
  let v := (x-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr (ha.trans hb)
  have hv : 0 < v := div_pos (sub_pos.mpr ha) hd
  have hv1 : v < 1 := (div_lt_one hd).2 (by linarith)
  have hs := sq_sqrt hv.le
  have hspos := sqrt_pos.2 hv
  have ha' := hasDerivAt_arcsin (x := √v) (by linarith) (by nlinarith)
  have hscale := ((hasDerivAt_id x).sub_const a).div_const (b-a)
  have hroot := (hasDerivAt_sqrt hv.ne').comp x hscale
  have hchain := (ha'.comp x hroot).const_mul (2/π)
  have hprod : (x-a)*(b-x) = v*(1-v)*(b-a)^2 := by
    dsimp [v]
    field_simp [hd.ne']
    ring
  have hsprod : √((x-a)*(b-x)) = √v * √(1-v) * (b-a) := by
    rw [hprod, sqrt_mul (mul_nonneg hv.le (sub_nonneg.mpr hv1.le)),
      sqrt_mul hv.le, sqrt_sq hd.le]
  change HasDerivAt (cdf a b) _ x at hchain
  convert hchain using 1
  unfold density
  rw [ite_eq_left ⟨ha, hb⟩, hsprod, hs]
  field_simp

/-- The fundamental theorem applies even when a limit of integration is an
endpoint: nonnegativity of the derivative gives the required integrability. -/
theorem interval_mass {a b l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
    ∫ t in l..r, density a b t = cdf a b r - cdf a b l := by
  have hd : ∀ t ∈ Ioo l r, HasDerivAt (cdf a b) (density a b t) t :=
    fun t ht => hasDerivAt_cdf (hal.trans_lt ht.1) (ht.2.trans_le hrb)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr (cdf_continuous a b).continuousOn hd
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (cdf_continuous a b).continuousOn
  · simpa [min_eq_left hlr, max_eq_right hlr] using hd
  · exact fun t _ => density_nonneg a b t

theorem total_mass {a b : ℝ} (hab : a < b) : ∫ t in a..b, density a b t = 1 := by
  rw [interval_mass le_rfl hab.le le_rfl, cdf_right hab le_rfl, cdf_left hab le_rfl, sub_zero]

/-- Integrating the proposed density on each lower half-line recovers the CDF,
including when the cut lies outside the support. -/
theorem lower_mass {a b : ℝ} (hab : a < b) (x : ℝ) :
    ∫ t in Iic x, density a b t = cdf a b x := by
  by_cases hxa : x ≤ a
  · rw [cdf_left hab hxa]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact ite_eq_right (fun h => (not_lt_of_ge ((mem_Iic.mp ht).trans hxa)) h.1)
  let r := min x b
  have har : a ≤ r := le_min (le_of_not_ge hxa) hab.le
  have hrx : r ≤ x := min_le_left _ _
  have hrb : r ≤ b := min_le_right _ _
  have hcut : ∫ t in Iic x, density a b t = ∫ t in Ioc a r, density a b t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    · exact fun t ht => ht.2.trans hrx
    · intro t ht
      apply ite_eq_right
      exact fun h => ht.2 ⟨h.1, le_min ht.1 h.2.le⟩
  rw [hcut, ← intervalIntegral.integral_of_le har, interval_mass le_rfl har hrb,
    cdf_left hab le_rfl, sub_zero]
  rcases le_total x b with h | h
  · simp [r, min_eq_left h]
  · simp [r, min_eq_right h, cdf_right hab h, cdf_right hab le_rfl]

theorem density_integrable {a b : ℝ} : Integrable (density a b) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Ioc a b) ?_).mp
  · exact intervalIntegral.integrableOn_deriv_of_nonneg (cdf_continuous a b).continuousOn
      (fun _ h => hasDerivAt_cdf h.1 h.2) (fun t _ => density_nonneg a b t)
  · intro t h
    by_contra hn
    exact h (ite_eq_right (fun hp => hn ⟨hp.1, hp.2.le⟩))

/-- Any probability measure with the stated arcsine CDF has this Lebesgue density.
The CDF is the distributional input; the density formula is the conclusion. -/
theorem law_eq_withDensity {a b : ℝ} (hab : a < b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hCDF : ∀ x, ProbabilityTheory.cdf μ x = cdf a b x) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (density a b x)) := by
  apply Measure.ext_of_Iic
  intro x
  rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
    density_integrable.integrableOn (Filter.Eventually.of_forall (density_nonneg a b)),
    lower_mass hab, ← hCDF, ProbabilityTheory.cdf_eq_real]
  simp

/-- Starting from the standard arcsine CDF, take the law of a + (b - a) U.
This is the rescaling used in the definition on [a,b]. -/
theorem affine_law {a b : ℝ} (hab : a < b) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hstandard : ∀ x, ProbabilityTheory.cdf ν x = cdf 0 1 x) :
    ν.map (fun t => a + (b-a)*t) = volume.withDensity (fun x => ENNReal.ofReal (density a b x)) := by
  let f : ℝ → ℝ := fun t => a + (b-a)*t
  have hf : Measurable f := by dsimp [f]; fun_prop
  apply law_eq_withDensity hab (ν.map f)
  intro x
  have preim : f ⁻¹' Iic x = Iic ((x-a)/(b-a)) := by
    ext t
    change a + (b-a)*t ≤ x ↔ t ≤ (x-a)/(b-a)
    rw [le_div_iff₀ (sub_pos.mpr hab)]
    constructor <;> intro h <;> linarith [mul_comm t (b-a)]
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hf measurableSet_Iic, preim]
  change ν.real (Iic _) = _
  rw [← ProbabilityTheory.cdf_eq_real, hstandard]
  simp [cdf]

open ProbabilityTheory

private theorem standard_pdf (x : ℝ) :
    betaPDFReal (1/2) (1/2) x = density 0 1 x := by
  have hβ : beta (1/2) (1/2) = π := by
    rw [beta, add_halves, Gamma_one, Gamma_one_half_eq, div_one, mul_self_sqrt pi_pos.le]
  by_cases h : 0 < x ∧ x < 1
  · simp only [betaPDFReal, density, ite_eq_left h, hβ, sub_zero]
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg h.1.le,
      Real.rpow_neg (sub_nonneg.mpr h.2.le), ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul h.1.le]
    ring
  · simp [betaPDFReal, density, h]

/-- The density theorem starting from Beta(1/2,1/2), with no assumed CDF. -/
theorem arcsine_density {a b : ℝ} (hab : a < b) :
    (betaMeasure (1/2) (1/2)).map (fun t => a + (b-a)*t) =
      volume.withDensity (fun x => ENNReal.ofReal (density a b x)) := by
  have : IsProbabilityMeasure (betaMeasure (1/2) (1/2)) := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  apply affine_law hab
  intro x
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, betaMeasure, withDensity_apply _ measurableSet_Iic]
  simp only [betaPDF, standard_pdf]
  rw [← ofReal_integral_eq_lintegral_ofReal density_integrable.integrableOn
    (Filter.Eventually.of_forall (density_nonneg 0 1)), ENNReal.toReal_ofReal, lower_mass (by norm_num : (0:ℝ) < 1)]
  exact integral_nonneg (density_nonneg 0 1)

#print axioms arcsine_density

end Arcsine
