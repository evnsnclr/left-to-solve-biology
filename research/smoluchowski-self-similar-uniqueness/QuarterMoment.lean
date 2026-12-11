import Statements.«smoluchowski-self-similar-uniqueness»
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A necessary singularity of every positive-mass quarter-power profile

The proof only uses the definitions in the candidate statement. In particular,
it never assumes existence or uniqueness. This file is a partial result.
-/

namespace Bio.smoluchowski_self_similar_uniqueness

open MeasureTheory Set Filter Topology

/-- Integral Grönwall with a locally integrable coefficient, including the
left endpoint. On short intervals the coefficient has integral less than one.
Continuous induction propagates the vanishing of the cumulative integral. -/
theorem vanishing_of_volterra_bound {u c : ℝ → ℝ}
    (ui : IntegrableOn u (Ioi 0)) (un : 0 ≤ᵐ[volume.restrict (Ioi 0)] u)
    (ci : ∀ B : ℝ, 0 < B → IntegrableOn c (Icc 0 B))
    (cn : ∀ x : ℝ, 0 < x → 0 ≤ c x)
    (bound : ∀ᵐ x ∂volume.restrict (Ioi 0), u x ≤ c x * (∫ t in Ioc 0 x, u t)) :
    u =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let U (x : ℝ) := ∫ t in Ioc 0 x, u t
  let C (x : ℝ) := ∫ t in Ioc 0 x, c t
  have hu (b : ℝ) : IntegrableOn u (Ioc 0 b) := ui.mono_set Ioc_subset_Ioi_self
  have hn (b : ℝ) : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] u :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self un
  have mono : Monotone U := fun a b hab =>
    setIntegral_mono_set (hu b) (hn b) (Ioc_subset_Ioc_right hab).eventuallyLE
  have vanish (B : ℝ) (hB : 0 < B) : U B = 0 := by
    have Uc : ContinuousOn U (Icc 0 B) :=
      intervalIntegral.continuousOn_primitive ((hu B).congr_set_ae Ioc_ae_eq_Icc.symm)
    have Cc : ContinuousOn C (Icc 0 B) := intervalIntegral.continuousOn_primitive (ci B hB)
    let S := U ⁻¹' ({0} : Set ℝ)
    have Sc : IsClosed (S ∩ Icc 0 B) := by
      rw [inter_comm]
      exact Uc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have zero : (0 : ℝ) ∈ S := by simp [S, U]
    suffices Icc 0 B ⊆ S from this ⟨hB.le, le_rfl⟩
    apply Sc.Icc_subset_of_forall_mem_nhdsWithin zero
    rintro a ⟨ha, ha0, haB⟩
    change U a = 0 at ha
    have ca : ContinuousWithinAt C (Ioi a) a :=
      (Cc a ⟨ha0, haB.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGT haB) (Icc_subset_Icc_left ha0))
    have small : ∀ᶠ b in 𝓝[>] a, C b < C a + 1 :=
      ca.eventually (gt_mem_nhds (lt_add_one (C a)))
    filter_upwards [small, Ioc_mem_nhdsGT haB] with b hb hab
    change U b = 0
    have sub : Ioc a b ⊆ Ioi 0 := fun _ h => ha0.trans_lt h.1
    have uab := ui.mono_set sub
    have cab := (ci B hB).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha0 hab.2))
    have cab' : (∫ t in Ioc a b, c t) < 1 := by
      have add : C b = C a + ∫ t in Ioc a b, c t := by
        unfold C
        rw [← Ioc_union_Ioc_eq_Ioc ha0 hab.1.le]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((ci B hB).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right haB.le))) cab
      linarith
    have Uab : U b = ∫ t in Ioc a b, u t := by
      calc
        U b = U a + ∫ t in Ioc a b, u t := by
          unfold U
          rw [← Ioc_union_Ioc_eq_Ioc ha0 hab.1.le]
          exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hu a) uab
        _ = _ := by rw [ha, zero_add]
    have est : U b ≤ (∫ t in Ioc a b, c t) * U b := by
      calc
        U b = ∫ t in Ioc a b, u t := Uab
        _ ≤ ∫ t in Ioc a b, c t * U b := by
          apply integral_mono_ae uab (Integrable.mul_const cab _)
          filter_upwards [ae_restrict_of_ae_restrict_of_subset sub bound,
            ae_restrict_mem measurableSet_Ioc] with t ht ht'
          exact ht.trans (mul_le_mul_of_nonneg_left (mono ht'.2) (cn t (sub ht')))
        _ = _ := integral_mul_const _ _
    exact le_antisymm (le_of_not_gt fun h =>
      (not_lt.mpr est) (by simpa using mul_lt_mul_of_pos_right cab' h))
      (integral_nonneg_of_ae (hn b))
  have cover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n + 1 : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn'⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, le_trans hn'.le (lt_add_one _).le⟩
    · intro hx
      obtain ⟨n, hn'⟩ := mem_iUnion.mp hx
      exact hn'.1
  rw [cover]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  exact (integral_eq_zero_iff_of_nonneg_ae (hn _) (hu _)).mp (vanish _ (by positivity))


/-- The positive-mass flux equation rules out a finite quarter moment.
An assumed finite moment H bounds the tail factor in the flux by H, giving
u(x) ≤ (H/2) x^(-3/4) ∫₀ˣ u for u(x) = x^(1/4) f(x). -/
theorem quarter_moment_diverges {M : ℝ} {f : ℝ → ℝ} (hM : 0 < M) (p : IsProfile M f) :
    ¬ IntegrableOn (weighted f) (Ioi 0) := by
  intro ui
  obtain ⟨hf, _, hm, _, hflux⟩ := p
  let u := weighted f
  let H := ∫ t in Ioi 0, u t
  have un : 0 ≤ᵐ[volume.restrict (Ioi 0)] u := by
    filter_upwards [hf, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _) hx
  have hH : 0 ≤ H := integral_nonneg_of_ae un
  let c (x : ℝ) := H / 2 * x ^ ((1 : ℝ) / 4 - 1)
  have ci (B : ℝ) (hB : 0 < B) : IntegrableOn c (Icc 0 B) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ ((1 : ℝ) / 4 - 1)) (Ioo 0 B) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hB).mpr (by norm_num)
    exact Integrable.const_mul (hp.congr_set_ae Ioo_ae_eq_Icc.symm) _
  have cn (x : ℝ) (hx : 0 < x) : 0 ≤ c x :=
    mul_nonneg (div_nonneg hH (by norm_num)) (Real.rpow_nonneg hx.le _)
  have bound : ∀ᵐ x ∂volume.restrict (Ioi 0), u x ≤ c x * (∫ t in Ioc 0 x, u t) := by
    filter_upwards [hflux, ae_restrict_mem measurableSet_Ioi] with x fx hx
    have xp : 0 < x := hx
    have cut : Ioo 0 x ⊆ Ioi 0 := Ioo_subset_Ioi_self
    have est : 2 * x ^ 2 * f x ≤ (x * H) * (∫ t in Ioc 0 x, u t) := by
      rw [fx.2, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      apply integral_mono_ae fx.1 (Integrable.const_mul (ui.mono_set cut) _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset cut un] with y hy hyn
      have uy : 0 ≤ u y := hyn
      have tail : (∫ z in Ioi (x-y), u z) ≤ H :=
        setIntegral_mono_set ui un (Ioi_subset_Ioi (sub_nonneg.mpr hy.2.le)).eventuallyLE
      calc
        crossing f x y ≤ y * u y * H :=
          mul_le_mul_of_nonneg_left tail (mul_nonneg hy.1.le uy)
        _ ≤ x * u y * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy.2.le uy) hH
        _ = x * H * u y := by ring
    have rpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos xp _
    have e := mul_le_mul_of_nonneg_left est (div_nonneg rpos.le (show 0 ≤ 2 * x ^ 2 by positivity))
    calc
      u x = x ^ ((1 : ℝ) / 4) / (2 * x ^ 2) * (2 * x ^ 2 * f x) := by
        unfold u weighted
        field_simp
      _ ≤ _ := e
      _ = c x * (∫ t in Ioc 0 x, u t) := by
        unfold c
        rw [Real.rpow_sub_one xp.ne']
        field_simp
  have z := vanishing_of_volterra_bound ui un ci cn bound
  have mz : (fun x => x * f x) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [z, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have key : x ^ ((1 : ℝ) / 4) * f x = 0 := hx
    have fz := (mul_eq_zero.mp key).resolve_left (Real.rpow_pos_of_pos hx0 _).ne'
    exact mul_eq_zero_of_right x fz
  have : M = 0 := by
    rw [← hm, integral_congr_ae mz]
    exact integral_zero ℝ ℝ
  exact hM.ne' this

/-- Even a single positive-size loss integral for the product kernel fails.
This is precisely why it cannot be required separately in this profile class. -/
theorem loss_diverges {M x : ℝ} {f : ℝ → ℝ} (hM : 0 < M) (p : IsProfile M f) (hx : 0 < x) :
    ¬ IntegrableOn (fun y : ℝ => (x * y) ^ ((1 : ℝ) / 4) * f y) (Ioi 0) := by
  intro h
  apply quarter_moment_diverges hM p
  have h' : IntegrableOn (fun y : ℝ =>
      (x ^ ((1 : ℝ) / 4))⁻¹ * ((x * y) ^ ((1 : ℝ) / 4) * f y)) (Ioi 0) :=
    Integrable.const_mul h _
  apply h'.congr_fun _ measurableSet_Ioi
  intro y hy
  have hx' := (Real.rpow_pos_of_pos hx ((1 : ℝ) / 4)).ne'
  simp only [weighted, Real.mul_rpow hx.le (le_of_lt hy), mul_assoc, inv_mul_cancel_left₀ hx']

/-- The equal-exponent kernel of PR 42 has an extra factor of two.
This rules out its separate loss assumption even after rescaling density. -/
theorem symmetric_loss_diverges {M x A : ℝ} {f : ℝ → ℝ} (hM : 0 < M)
    (p : IsProfile M f) (hx : 0 < x) (hA : A ≠ 0) :
    ¬ IntegrableOn (fun y : ℝ =>
      (x ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) +
       x ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4)) * (A * f y)) (Ioi 0) := by
  intro h
  apply loss_diverges hM p hx
  have t := Integrable.const_mul h (2 * A)⁻¹
  refine IntegrableOn.congr_fun t ?_ measurableSet_Ioi
  intro y hy
  simp only [Real.mul_rpow hx.le (le_of_lt hy)]
  field_simp
  ring

end Bio.smoluchowski_self_similar_uniqueness

#print axioms Bio.smoluchowski_self_similar_uniqueness.symmetric_loss_diverges

#print axioms Bio.smoluchowski_self_similar_uniqueness.quarter_moment_diverges
#print axioms Bio.smoluchowski_self_similar_uniqueness.loss_diverges
