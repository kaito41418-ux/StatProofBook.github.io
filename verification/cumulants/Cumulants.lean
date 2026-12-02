import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Complex MeasureTheory Filter
open scoped Topology RealInnerProductSpace BigOperators

namespace JointCumulants

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalization used for derivatives of a characteristic function. -/
noncomputable def normalized {n : ℕ} (f : E → ℂ) (v : Fin n → E) : ℂ :=
  I⁻¹ ^ n * iteratedFDeriv ℝ n f 0 v

private theorem chain {n : ℕ} (g : ℂ → ℂ) (f : E → ℂ) (v : Fin n → E)
    (hg : ContDiffAt ℂ n g (f 0)) (hf : ContDiffAt ℝ n f 0) :
    normalized (g ∘ f) v = ∑ c : OrderedFinpartition n,
      iteratedDeriv c.length g (f 0) * ∏ j, normalized f (v ∘ c.emb j) := by
  classical
  unfold normalized
  rw [iteratedFDeriv_comp (hg.restrict_scalars ℝ) hf le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let w := fun j => iteratedFDeriv ℝ (c.partSize j) f 0 (v ∘ c.emb j)
  change I⁻¹ ^ n * iteratedFDeriv ℝ c.length g (f 0) w =
    iteratedDeriv c.length g (f 0) * ∏ j, (I⁻¹ ^ c.partSize j * w j)
  have hgc : ContDiffAt ℂ c.length g (f 0) := hg.of_le (by exact_mod_cast c.length_le)
  rw [← hgc.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  change I⁻¹ ^ n * iteratedFDeriv ℂ c.length g (f 0) w = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, Finset.prod_mul_distrib]
  have hp : ∏ j, I⁻¹ ^ c.partSize j = I⁻¹ ^ n := by
    simpa using c.prod_sigma_eq_prod (fun _ => I⁻¹)
  rw [hp]
  ring

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [IsProbabilityMeasure μ]

/-- Joint moment of the real projections along the listed directions. -/
noncomputable def moment {n : ℕ} (v : Fin n → E) : ℂ :=
  ∫ y, (∏ i, ⟪y, v i⟫ : ℝ) ∂μ

/-- Mixed derivative of the principal log characteristic function at zero,
with the usual factor i raised to minus the derivative order. -/
noncomputable def cumulant {n : ℕ} (v : Fin n → E) : ℂ :=
  normalized (Complex.log ∘ charFun μ) v

private theorem normalized_charFun {n : ℕ} (h : MemLp id n μ) (v : Fin n → E) :
    normalized (charFun μ) v = moment μ v := by
  unfold normalized moment
  rw [iteratedFDeriv_charFun h]
  simp [← mul_assoc, ← mul_pow]

omit [BorelSpace E] [SecondCountableTopology E] in
private theorem log_smooth {n : ℕ} :
    ContDiffAt ℂ n Complex.log (charFun μ 0) := by
  apply Complex.contDiffAt_log
  simp

theorem cumulant_from_moments {n : ℕ} (hn : 0 < n) (h : MemLp id n μ) (v : Fin n → E) :
    cumulant μ v = ∑ c : OrderedFinpartition n,
      ((-1 : ℂ) ^ (c.length-1) * (c.length-1).factorial) *
      ∏ j, moment μ (v ∘ c.emb j) := by
  classical
  unfold cumulant
  rw [chain _ _ _ (log_smooth μ) (contDiff_charFun h).contDiffAt]
  apply Finset.sum_congr rfl
  intro c _
  have hd : iteratedDeriv c.length Complex.log (charFun μ 0) =
      (-1 : ℂ) ^ (c.length-1) * (c.length-1).factorial := by
    have k := c.length_pos hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
    simp [hm, iteratedDeriv_succ_log Complex.one_mem_slitPlane]
  rw [hd]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact normalized_charFun μ (h.mono_exponent (by exact_mod_cast c.partSize_le j)) _

theorem moment_from_cumulants {n : ℕ} (h : MemLp id n μ) (v : Fin n → E) :
    moment μ v = ∑ c : OrderedFinpartition n, ∏ j, cumulant μ (v ∘ c.emb j) := by
  classical
  let L := Complex.log ∘ charFun μ
  have hL : ContDiffAt ℝ n L 0 :=
    ((log_smooth μ).restrict_scalars ℝ).comp 0 (contDiff_charFun h).contDiffAt
  have eqnear : Complex.exp ∘ L =ᶠ[𝓝 0] charFun μ := by
    have hn : charFun μ 0 ≠ 0 := by simp
    filter_upwards [(continuous_charFun.continuousAt.eventually_ne hn)] with t ht
    exact Complex.exp_log ht
  rw [← normalized_charFun μ h v]
  have heq : normalized (charFun μ) v = normalized (Complex.exp ∘ L) v := by
    unfold normalized
    rw [(eqnear.iteratedFDeriv ℝ n).eq_of_nhds]
  rw [heq, chain _ _ _ Complex.contDiff_exp.contDiffAt hL]
  simp [cumulant, L, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

section Coordinates

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
  (X : Ω → EuclideanSpace ℝ (Fin d))

noncomputable def coordinateMoment {n : ℕ} (s : Fin n → Fin d) : ℂ :=
  ∫ ω, (∏ i, X ω (s i) : ℝ) ∂P

noncomputable def coordinateCumulant {n : ℕ} (s : Fin n → Fin d) : ℂ :=
  cumulant (P.map X) (fun i => EuclideanSpace.single (s i) 1)

omit [IsProbabilityMeasure P] in
private theorem moment_coordinates {n : ℕ} (s : Fin n → Fin d) (hx : AEMeasurable X P) :
    moment (P.map X) (fun i => EuclideanSpace.single (s i) 1) = coordinateMoment P X s := by
  unfold moment coordinateMoment
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [integral_map hx (by fun_prop)]

/-- Both partition identities for a finite family of real random variables.
The direction list can select any coordinates, and can repeat a coordinate. -/
theorem moment_cumulant_relations {n : ℕ} (hn : 0 < n) (hnd : n ≤ d)
    (hX : ∀ j, MemLp (fun ω => X ω j) d P) (s : Fin n → Fin d) :
    (coordinateMoment P X s = ∑ c : OrderedFinpartition n,
       ∏ j, coordinateCumulant P X (s ∘ c.emb j)) ∧
    (coordinateCumulant P X s = ∑ c : OrderedFinpartition n,
       ((-1 : ℂ) ^ (c.length-1) * (c.length-1).factorial) *
       ∏ j, coordinateMoment P X (s ∘ c.emb j)) := by
  classical
  have hm : MemLp X d P := MemLp.of_eval_piLp hX
  have hx := hm.aestronglyMeasurable.aemeasurable
  have hd : MemLp id n (P.map X) :=
    (memLp_map_measure_iff (g := id) (by fun_prop) hx).2
      (hm.mono_exponent (by exact_mod_cast hnd))
  let v := fun i => EuclideanSpace.single (s i) (1 : ℝ)
  constructor
  · rw [← moment_coordinates P X s hx]
    exact moment_from_cumulants (P.map X) hd v
  · change cumulant (P.map X) v = _
    rw [cumulant_from_moments (P.map X) hn hd v]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact moment_coordinates P X (s ∘ c.emb j) hx

end Coordinates

#print axioms moment_cumulant_relations

end JointCumulants
