import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Statements.«smoluchowski-self-similar-uniqueness»
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniqueness after matching one Mellin integral

An energy identity for the signed pair of exponentials and the L² bound
for the remaining positive kernel. The hypotheses are on the transformed
functions. No assertion that a flux profile has been transformed in Lean.
-/

open MeasureTheory Real Filter Function Set

namespace QuarterComparison
noncomputable section

/-- The space used for the comparison. -/
structure Test (j : ℝ → ℝ) : Prop where
  cont : Continuous j
  int : Integrable j
  bdd : ∃ C : ℝ, ∀ t : ℝ, ‖j t‖ ≤ C

theorem Test.prod {j g : ℝ → ℝ} (hj : Test j) (hg : Test g) :
    Integrable (fun t => j t * g t) := by
  obtain ⟨C,hC⟩ := hg.bdd
  exact hj.int.mul_bdd hg.cont.aestronglyMeasurable (Eventually.of_forall hC)

theorem Test.sq {j : ℝ → ℝ} (hj : Test j) : Integrable (fun t => j t ^ 2) := by
  simpa only [pow_two] using hj.prod hj

theorem Test.sub {j g : ℝ → ℝ} (hj : Test j) (hg : Test g) : Test (fun t => j t - g t) := by
  obtain ⟨A,hA⟩ := hj.bdd
  obtain ⟨B,hB⟩ := hg.bdd
  exact ⟨hj.cont.sub hg.cont, hj.int.sub hg.int,
    A+B, fun t => (norm_sub_le _ _).trans (add_le_add (hA t) (hB t))⟩

theorem Test.shift {j : ℝ → ℝ} (hj : Test j) (v : ℝ) : Test (fun t => j (t + v)) := by
  obtain ⟨A,hA⟩ := hj.bdd
  exact ⟨hj.cont.comp (continuous_id.add continuous_const), hj.int.comp_add_right v,
    A, fun t => hA (t+v)⟩

def future (k j : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v, k v * j (t+v)

/-- Cauchy-Schwarz for one shift, followed by an absolutely justified swap. -/
theorem future_bound {j k : ℝ → ℝ} (hj : Test j) (ki : Integrable k) (kn : ∀ v, 0 ≤ k v) :
    Integrable (fun t => j t * future k j t) ∧
    (∫ t, j t * future k j t) ≤ (∫ v, k v) * ∫ t, j t ^ 2 := by
  let F (t v : ℝ) := (j t * k v) * j (t+v)
  have fi : Integrable (uncurry F) (volume.prod volume) := by
    obtain ⟨A,hA⟩ := hj.bdd
    exact (hj.int.mul_prod ki).mul_bdd
      (hj.cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p : ℝ × ℝ => hA (p.1+p.2))
  have left (t : ℝ) : j t * future k j t = ∫ v, F t v := by
    unfold future F
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [left]
  refine ⟨fi.integral_prod_left, ?_⟩
  rw [integral_integral_swap fi, ← integral_mul_const]
  refine integral_mono fi.integral_prod_right (ki.mul_const _) ?_
  intro v
  have one : (∫ t, j t * j (t+v)) ≤ ∫ t, j t ^ 2 := by
    have si := (hj.shift v).sq
    have h : (∫ t, j t * j (t+v)) ≤ ∫ t, (j t ^ 2 + j (t+v) ^ 2) * (1/2) := by
      refine integral_mono (hj.prod (hj.shift v)) ((hj.sq.add si).mul_const _) ?_
      intro t
      change j t * j (t+v) ≤ (j t ^ 2 + j (t+v) ^ 2) * (1/2)
      linarith [sq_nonneg (j t - j (t+v))]
    rw [integral_mul_const, integral_add hj.sq si,
      integral_add_right_eq_self (fun t => j t ^ 2) v] at h
    linarith
  have eq : (fun t => F t v) = fun t => k v * (j t * j (t+v)) := by
    funext t
    unfold F
    ring
  change (∫ t, F t v) ≤ k v * ∫ t, j t ^ 2
  rw [eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left one (kn v)

/-- Signed past contribution. The two rates differ by one and
(1/4)(15/11) = (15/16)(4/11). -/
theorem past_bound {j P Q : ℝ → ℝ} (hj : Test j) (hp : Test P) (hq : Test Q)
    (p' : ∀ t, HasDerivAt P (j t - 15/11 * P t) t)
    (q' : ∀ t, HasDerivAt Q (j t - 4/11 * Q t) t) :
    (∫ t, (1/4 : ℝ)*(j t * P t) - 15/16*(j t * Q t)) ≤ 0 := by
  let E (t : ℝ) := 1/8 * P t ^ 2 - 15/32 * Q t ^ 2 - 15/44 * (Q t - P t)^2
  let D (t : ℝ) := 1/4*(j t * P t) - 15/16*(j t * Q t) + 285/484 * (Q t - P t)^2
  have der (t : ℝ) : HasDerivAt E (D t) t := by
    unfold E D
    convert! ((((p' t).pow 2).const_mul (1/8 : ℝ)).sub
      (((q' t).pow 2).const_mul (15/32 : ℝ))).sub
      ((((q' t).sub (p' t)).pow 2).const_mul (15/44 : ℝ)) using 1
    simp only [Pi.sub_apply]
    ring
  have ei : Integrable E := ((hp.sq.const_mul _).sub (hq.sq.const_mul _)).sub
    ((hq.sub hp).sq.const_mul _)
  have pi : Integrable (fun t => (1/4 : ℝ)*(j t * P t) - 15/16*(j t * Q t)) :=
    ((hj.prod hp).const_mul _).sub ((hj.prod hq).const_mul _)
  have di : Integrable D := pi.add ((hq.sub hp).sq.const_mul _)
  rw [← integral_eq_zero_of_hasDerivAt_of_integrable der di ei]
  refine integral_mono pi di ?_
  intro t
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Every bounded integrable continuous solution of the normalized comparison
system vanishes. The unknown h need not be assumed bounded. -/
theorem comparison {j P Q k h w : ℝ → ℝ} (hj : Test j) (hp : Test P) (hq : Test Q)
    (p' : ∀ t, HasDerivAt P (j t - 15/11 * P t) t)
    (q' : ∀ t, HasDerivAt Q (j t - 4/11 * Q t) t)
    (ki : Integrable k) (kn : ∀ v, 0 ≤ k v) (km : (∫ v, k v) ≤ 3/5)
    (gg : 29/32 < Gamma (7/4))
    (sys : ∀ t, Gamma (7/4) * h t = 1/4 * P t - 15/16 * Q t + future k j t)
    (link : ∀ t, j t = w t * h t) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 3/2) :
    ∀ t, j t = 0 := by
  obtain ⟨fi,fb⟩ := future_bound hj ki kn
  have pb := past_bound hj hp hq p' q'
  have pi : Integrable (fun t => (1/4 : ℝ)*(j t * P t) - 15/16*(j t * Q t)) :=
    ((hj.prod hp).const_mul _).sub ((hj.prod hq).const_mul _)
  let c := Gamma (7/4) * (2/3)
  have est : (∫ t, c * j t ^ 2) ≤
      ∫ t, (1/4*(j t * P t) - 15/16*(j t * Q t)) + j t * future k j t := by
    refine integral_mono (hj.sq.const_mul _) (pi.add fi) ?_
    intro t
    have pos : 0 ≤ Gamma (7/4) := by linarith
    have b : 0 ≤ w t * (1 - 2/3*w t) :=
      mul_nonneg (hw t).1 (by linarith [(hw t).2])
    change c * j t ^ 2 ≤ (1/4*(j t * P t) - 15/16*(j t * Q t)) + j t * future k j t
    rw [link t]
    unfold c
    linarith only [mul_nonneg pos (mul_nonneg b (sq_nonneg (h t))),
      congrArg (fun u => w t * h t * u) (sys t)]
  rw [integral_const_mul, integral_add pi fi] at est
  intro t
  by_contra bad
  have epos : 0 < ∫ x, j x ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (hj.cont.pow 2) hj.sq
      (fun x => sq_nonneg _) (x := t) (pow_ne_zero 2 bad)
  have lt : (∫ v, k v) < c := by unfold c; linarith
  linarith [mul_lt_mul_of_pos_right lt epos]

end
end QuarterComparison
#print axioms QuarterComparison.future_bound
#print axioms QuarterComparison.past_bound
#print axioms QuarterComparison.comparison

/-!
# Explicit remainder kernel for the quarter-power problem

The integrable singularity at v = 0 is handled by a continuous primitive
majorant with a one-sided derivative bound. No expansion in an infinite
series is needed.
-/

open MeasureTheory Real Filter Set Topology

namespace QuarterComparison
noncomputable section

def radius (v : ℝ) := exp (-v)
def root (r : ℝ) := (1-r) ^ ((1:ℝ)/4)
def W (r : ℝ) := 1 - (1-r) ^ ((3:ℝ)/4) - 3/4*r - 3/32*r^2 - 5/128*r^3
def Wd (r : ℝ) := 3/4 / root r - 3/4 - 3/16*r - 15/128*r^2
def remainder (r : ℝ) := (r-1/4) / root r + 1/4 - 15/16*r

private theorem fourth {r : ℝ} (h : r ≤ 1) :
    root r ^ 4 = 1-r ∧ root r ^ 3 = (1-r)^((3:ℝ)/4) := by
  have h0 := sub_nonneg.mpr h
  unfold root
  rw [← rpow_mul_natCast h0, ← rpow_mul_natCast h0]
  norm_num

theorem W_nonneg {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ W r := by
  let y := root r
  have lo : 0 ≤ y := rpow_nonneg (by linarith) _
  have hi : y ≤ 1 := rpow_le_one (by linarith) (by linarith) (by norm_num)
  have a : r = 1-y^4 := by unfold y; linarith [(fourth hu).1]
  have b : (1-r)^((3:ℝ)/4) = y^3 := (fourth hu).2.symm
  have d := sub_nonneg.mpr hi
  have e : W r = (1-y)^4 * (15+60*y+150*y^2+172*y^3+148*y^4+
      100*y^5+50*y^6+20*y^7+5*y^8)/128 := by
    unfold W
    rw [b, a]
    ring
  rw [e]
  positivity

theorem W_growth {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    4 * W r ≤ r * Wd r ∧
    remainder r = 27/128*r^2 + 65/512*r^3 + r*Wd r + 1/4*W r := by
  let y := root r
  have lo : 0 < y := rpow_pos_of_pos (by linarith) _
  have hi : y ≤ 1 := rpow_le_one (by linarith) (by linarith) (by norm_num)
  have a : r = 1-y^4 := by unfold y; linarith [(fourth hu.le).1]
  have b : (1-r)^((3:ℝ)/4) = y^3 := (fourth hu.le).2.symm
  have d := sub_nonneg.mpr hi
  constructor
  · have e : y*(r*Wd r - 4*W r) = (1-y)^5 * (96+285*y+465*y^2+435*y^3+
        311*y^4+175*y^5+75*y^6+25*y^7+5*y^8)/128 := by
      unfold Wd W
      rw [b]
      change y * (r * (3/4/y - 3/4 - 3/16*r - 15/128*r^2) -
        4*(1-y^3-3/4*r-3/32*r^2-5/128*r^3)) = _
      rw [a]
      field_simp
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ lo
    rw [e]
    positivity
  · unfold remainder W Wd
    rw [b]
    change (r-1/4)/y+1/4-15/16*r = 27/128*r^2+65/512*r^3+
      r*(3/4/y-3/4-3/16*r-15/128*r^2)+1/4*(1-y^3-3/4*r-3/32*r^2-5/128*r^3)
    rw [a]
    field_simp
    ring

def shape (r : ℝ) := 297/896*r^2 + 715/9216*r^3 + 187/116*W r
def slope (r : ℝ) := 2*(297/896)*r + 3*(715/9216)*r^2 + 187/116*Wd r
def budget (v : ℝ) := exp (15/11*v) * shape (radius v)
def rate (v : ℝ) := exp (15/11*v) * (15/11 * shape (radius v) - radius v * slope (radius v))
def raw (v : ℝ) := exp (15/11*v) * remainder (radius v)
def kernel : ℝ → ℝ := (Ioi 0).indicator raw

theorem rate_estimate {v : ℝ} (hv : 0 < v) : 0 ≤ raw v ∧ raw v ≤ -rate v := by
  have hr : 0 ≤ radius v := (exp_pos _).le
  have hu : radius v < 1 := exp_lt_one_iff.mpr (by linarith)
  have hm := W_nonneg hr hu.le
  obtain ⟨hb,he⟩ := W_growth hr hu
  unfold raw rate shape slope
  constructor
  · apply mul_nonneg (exp_pos _).le
    linarith [sq_nonneg (radius v), show 0 ≤ radius v ^ 3 by positivity]
  · rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith

theorem budget_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt budget (rate v) v := by
  have hu : radius v < 1 := exp_lt_one_iff.mpr (by linarith)
  have hh : 0 < 1 - radius v := sub_pos.mpr hu
  have hd : HasDerivAt radius (-radius v) v := by
    unfold radius
    simpa using (hasDerivAt_id' v).neg.exp
  have hw : HasDerivAt (fun x => W (radius x)) (-radius v * Wd (radius v)) v := by
    have hpow := (hd.const_sub 1).rpow_const (p := (3:ℝ)/4) (Or.inl hh.ne')
    unfold W Wd
    convert! ((((hpow.const_sub 1).sub (hd.const_mul (3/4:ℝ))).sub
      ((hd.pow 2).const_mul (3/32:ℝ))).sub ((hd.pow 3).const_mul (5/128:ℝ))) using 1
    rw [show (3:ℝ)/4-1 = -(1/4) by norm_num, rpow_neg hh.le]
    unfold root
    ring
  have hs : HasDerivAt (fun x => shape (radius x)) (-radius v * slope (radius v)) v := by
    unfold shape slope
    convert! ((((hd.pow 2).const_mul (297/896:ℝ)).add
      ((hd.pow 3).const_mul (715/9216:ℝ))).add (hw.const_mul (187/116:ℝ))) using 1
    ring
  unfold budget rate
  convert! (((hasDerivAt_id' v).const_mul (15/11:ℝ)).exp.mul hs) using 1
  ring

theorem kernel_bound : Integrable kernel ∧ (∀ v, 0 ≤ kernel v) ∧
    (∫ v, kernel v) ≤ 3/5 := by
  have hc : Continuous budget := by
    unfold budget shape W radius
    fun_prop (disch := intros; norm_num)
  have h0 : budget 0 ≤ 3/5 := by
    norm_num [budget, shape, W, radius, zero_rpow]
  have hr : ∀ v ∈ Ioi (0:ℝ), HasDerivAt budget (rate v) v :=
    fun _ hv => budget_deriv hv
  have hn : ∀ v ∈ Ioi (0:ℝ), rate v ≤ 0 := by
    intro v hv
    linarith [(rate_estimate hv).1, (rate_estimate hv).2]
  have ha : AntitoneOn budget (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hc.continuousOn
      (f' := rate)
    · rw [interior_Ici]
      exact fun v hv => (hr v hv).hasDerivWithinAt
    · rw [interior_Ici]
      exact hn
  let A := fun t : ℝ => budget (max 0 t)
  have am : Antitone A := fun _ _ h => ha (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max_left _ h)
  have ap (t : ℝ) : 0 ≤ A t := by
    have hu : radius (max 0 t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
    have rp : 0 ≤ radius (max 0 t) := (exp_pos _).le
    have wp := W_nonneg rp hu
    unfold A budget shape
    positivity
  have lim : Tendsto budget atTop (𝓝 (⨅ t, A t)) := by
    have b : BddBelow (range A) := ⟨0, by rintro _ ⟨x,rfl⟩; exact ap x⟩
    apply (tendsto_atTop_ciInf am b).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [A, ht]
  have gp : 0 ≤ (⨅ t, A t) := le_ciInf ap
  have ri := integrableOn_Ioi_deriv_of_nonpos hc.continuousWithinAt hr hn lim
  have re := integral_Ioi_of_hasDerivAt_of_nonpos hc.continuousWithinAt hr hn lim
  have rm : Measurable raw := by
    unfold raw remainder root radius
    fun_prop (disch := intros; norm_num)
  have rb : ∀ᵐ v ∂volume.restrict (Ioi 0), raw v ≤ -rate v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (rate_estimate hv).2
  have rn : 0 ≤ᵐ[volume.restrict (Ioi 0)] raw := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (rate_estimate hv).1
  have integ : IntegrableOn raw (Ioi 0) :=
    Integrable.mono_nonneg (Integrable.neg ri) rm.aestronglyMeasurable rn rb
  refine ⟨integ.integrable_indicator measurableSet_Ioi, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ Ioi (0:ℝ)
    · rw [kernel, indicator_of_mem h]
      exact (rate_estimate h).1
    · rw [kernel, indicator_of_notMem h]
  · rw [kernel, integral_indicator measurableSet_Ioi]
    calc
      _ ≤ ∫ v in Ioi 0, -rate v := integral_mono_ae integ (Integrable.neg ri) rb
      _ ≤ 3/5 := by rw [integral_neg, re]; linarith

end
end QuarterComparison
#print axioms QuarterComparison.W_nonneg
#print axioms QuarterComparison.W_growth
#print axioms QuarterComparison.rate_estimate
#print axioms QuarterComparison.budget_deriv
#print axioms QuarterComparison.kernel_bound

namespace QuarterComparison
/-- A strict lower bound from log convexity and Γ(8) = 5040. -/
theorem gamma_lower : 29/32 < Real.Gamma (7/4) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := 31/4) (t := 35/4) (a := 3/4) (b := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3/4:ℝ)*(31/4)+1/4*(35/4) = (7:ℕ)+1 by norm_num,
    Real.Gamma_nat_eq_factorial] at h
  have gp (s : ℝ) (hs : 0 < s) := (Real.Gamma_pos_of_pos hs).le
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 4
  rw [mul_pow, ← Real.rpow_mul_natCast (gp _ (by norm_num)),
    ← Real.rpow_mul_natCast (gp (35/4) (by norm_num))] at h4
  norm_num [Nat.factorial] at h4
  have step : Real.Gamma (31/4) =
      (27/4)*(23/4)*(19/4)*(15/4)*(11/4)*(7/4)*Real.Gamma (7/4) := by
    rw [show (31:ℝ)/4 = 27/4+1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (27:ℝ)/4 = 23/4+1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (23:ℝ)/4 = 19/4+1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (19:ℝ)/4 = 15/4+1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (15:ℝ)/4 = 11/4+1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (11:ℝ)/4 = 7/4+1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  rw [show (35:ℝ)/4 = 31/4+1 by norm_num, Real.Gamma_add_one (by norm_num), step] at h4
  by_contra! hbad
  have up := pow_le_pow_left₀ (gp (7/4) (by norm_num)) hbad 4
  linarith

end QuarterComparison
#print axioms QuarterComparison.gamma_lower


/-!
# Removing the freedom to rescale

Set u(t) = exp(-t/4) U(exp t), j(t) = exp(-71t/44) B(exp t).
The equation below is the transformed profile equation, including its
individual, nonzero Mellin term. The theorem derives the moment matching
by rescaling and uses equality of mass only at the last step.
-/

open MeasureTheory Real Filter Function Set

namespace QuarterComparison
noncomputable section

def moment (a : ℝ) (j : ℝ → ℝ) := ∫ t, exp (a*t) * j t
def rescale (c : ℝ) (j : ℝ → ℝ) := fun t => exp (49/44*c) * j (t+c)

structure Model (u j P Q : ℝ → ℝ) : Prop where
  tj : Test j
  tp : Test P
  tq : Test Q
  dp : ∀ t, HasDerivAt P (j t - 15/11 * P t) t
  dq : ∀ t, HasDerivAt Q (j t - 4/11 * Q t) t
  u_range : ∀ t, 0 ≤ u t ∧ u t ≤ 3
  quad : ∀ t, j t = exp (-(49/44)*t) * u t ^ 2 / 4
  positive : 0 < moment (4/11) j
  system : ∀ t, Gamma (7/4) * (exp (-(49/44)*t) * u t) =
    1/4*P t - 15/16*Q t + future kernel j t + 15/16 * exp (-(4/11)*t) * moment (4/11) j

theorem moment_rescale (a c : ℝ) (j : ℝ → ℝ) :
    moment a (rescale c j) = exp ((49/44-a)*c) * moment a j := by
  unfold moment rescale
  rw [← integral_add_right_eq_self (fun t => exp (a*t) * j t) c, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

theorem Test.rescale_test {j : ℝ → ℝ} (hj : Test j) (c : ℝ) : Test (rescale c j) := by
  obtain ⟨A,hA⟩ := hj.bdd
  refine ⟨continuous_const.mul (hj.shift c).cont, (hj.shift c).int.const_mul _,
    ‖exp (49/44*c)‖*A, ?_⟩
  intro t
  unfold rescale
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

private theorem der_rescale {j P : ℝ → ℝ} {a : ℝ}
    (d : ∀ t, HasDerivAt P (j t - a * P t) t) (c t : ℝ) :
    HasDerivAt (rescale c P) (rescale c j t - a * rescale c P t) t := by
  unfold rescale
  convert! ((d (t+c)).comp t ((hasDerivAt_id' t).add_const c)).const_mul (exp (49/44*c)) using 1
  ring

theorem Model.rescaled {u j P Q : ℝ → ℝ} (m : Model u j P Q) (c : ℝ) :
    Model (fun t => u (t+c)) (rescale c j) (rescale c P) (rescale c Q) := by
  refine ⟨m.tj.rescale_test _, m.tp.rescale_test _, m.tq.rescale_test _,
    der_rescale m.dp c, der_rescale m.dq c, fun t => m.u_range _, ?_, ?_, ?_⟩
  · intro t
    have e : exp (-(49/44)*t) = exp (49/44*c) * exp (-(49/44)*(t+c)) := by
      rw [← exp_add]; congr 1; ring
    rw [rescale, m.quad, e]
    ring
  · rw [moment_rescale]
    exact mul_pos (exp_pos _) m.positive
  · intro t
    have e : exp (-(49/44)*t) = exp (49/44*c) * exp (-(49/44)*(t+c)) := by
      rw [← exp_add]; congr 1; ring
    have g : exp (-(4/11)*t) * exp ((49/44-4/11)*c) =
        exp (49/44*c) * exp (-(4/11)*(t+c)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have f : future kernel (rescale c j) t = exp (49/44*c) * future kernel j (t+c) := by
      unfold future rescale
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [add_right_comm t v c]
      ring
    rw [moment_rescale, f, rescale, rescale, e]
    linear_combination exp (49/44*c) * m.system (t+c) - 15/16 * moment (4/11) j * g

theorem future_sub {j g : ℝ → ℝ} (hj : Test j) (hg : Test g) (t : ℝ) :
    future kernel (fun x => j x - g x) t = future kernel j t - future kernel g t := by
  have integ {b : ℝ → ℝ} (hb : Test b) : Integrable (fun v => kernel v * b (t+v)) := by
    obtain ⟨C,hC⟩ := hb.bdd
    exact kernel_bound.1.mul_bdd (hb.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => hC (t+v))
  unfold future
  simp_rw [mul_sub]
  exact integral_sub (integ hj) (integ hg)

variable {u j P Q v g R S : ℝ → ℝ}

/-- Comparison after the two additional Mellin integrals have been matched. -/
theorem matched (m : Model u j P Q) (n : Model v g R S)
    (eq : moment (4/11) j = moment (4/11) g) : j = g ∧ u = v := by
  let h (t : ℝ) := exp (-(49/44)*t) * (u t - v t)
  let w (t : ℝ) := (u t + v t)/4
  have p' (t : ℝ) : HasDerivAt (fun x => P x - R x)
      ((j t - g t) - 15/11*(P t - R t)) t := by
    convert! (m.dp t).sub (n.dp t) using 1
    ring
  have q' (t : ℝ) : HasDerivAt (fun x => Q x - S x)
      ((j t - g t) - 4/11*(Q t - S t)) t := by
    convert! (m.dq t).sub (n.dq t) using 1
    ring
  have z : ∀ t, j t - g t = 0 := by
    refine comparison (h := h) (w := w) (m.tj.sub n.tj) (m.tp.sub n.tp) (m.tq.sub n.tq)
      p' q' kernel_bound.1 kernel_bound.2.1 kernel_bound.2.2 gamma_lower ?_ ?_ ?_
    · intro t
      rw [future_sub m.tj n.tj]
      unfold h
      have m' := m.system t
      rw [eq] at m'
      linarith only [m', n.system t]
    · intro t
      unfold h w
      rw [m.quad, n.quad]
      ring
    · intro t
      unfold w
      constructor <;> linarith [(m.u_range t).1, (n.u_range t).1, (m.u_range t).2,
        (n.u_range t).2]
  refine ⟨funext fun t => sub_eq_zero.mp (z t), ?_⟩
  funext t
  have d := z t
  rw [m.quad, n.quad] at d
  have r : (u t - v t) * (u t + v t) = 0 := by
    apply mul_left_cancel₀ (exp_pos (-(49/44)*t)).ne'
    linarith
  rcases mul_eq_zero.mp r with h1|h1
  · exact sub_eq_zero.mp h1
  · linarith [(m.u_range t).1, (n.u_range t).1]

/-- At positive equal mass, no equality of the extra moment is assumed. -/
theorem uniqueness (m : Model u j P Q) (n : Model v g R S)
    (mass : moment (27/44) j = moment (27/44) g) (pos : 0 < moment (27/44) g) :
    j = g ∧ u = v := by
  let c := (4/3) * log (moment (4/11) j / moment (4/11) g)
  have matchL : moment (4/11) j = moment (4/11) (rescale c g) := by
    rw [moment_rescale, show (49/44-4/11)*c =
      log (moment (4/11) j / moment (4/11) g) by unfold c; ring,
      exp_log (div_pos m.positive n.positive), div_mul_cancel₀ _ n.positive.ne']
  obtain ⟨a,b⟩ := matched m (n.rescaled c) matchL
  have cm := mass
  rw [a, moment_rescale] at cm
  have e : exp ((49/44-27/44)*c) = 1 := by
    apply mul_right_cancel₀ pos.ne'
    simpa only [one_mul] using cm
  have cz : c = 0 := by
    have h := congrArg log e
    rw [log_exp, log_one] at h
    linarith
  constructor
  · funext t
    simpa [rescale, cz] using congrFun a t
  · funext t
    simpa [cz] using congrFun b t

end
end QuarterComparison

#print axioms QuarterComparison.moment_rescale
#print axioms QuarterComparison.Model.rescaled
#print axioms QuarterComparison.matched
#print axioms QuarterComparison.uniqueness

/-! # A single integral equation in logarithmic coordinates

This section constructs both auxiliary functions and checks their
regularity and differential equations, starting with the full kernel.
-/

open MeasureTheory Real Filter Function Set Topology

namespace QuarterComparison
noncomputable section

def leftKernel (a : ℝ) := (Iic (0 : ℝ)).indicator (fun v => exp (a*v))
def past (a : ℝ) (j : ℝ → ℝ) := future (leftKernel a) j

def logKernel (v : ℝ) :=
  if v ≤ 0 then 1/4 * exp (15/11*v)
  else exp (15/11*v) * ((radius v - 1/4) / root (radius v) + 1/4)

theorem left_int {a : ℝ} (ha : 0 < a) : Integrable (leftKernel a) :=
  (integrableOn_exp_mul_Iic ha 0).integrable_indicator measurableSet_Iic

theorem Test.action {j k : ℝ → ℝ} (hj : Test j) (ki : Integrable k) (t : ℝ) :
    Integrable (fun v => k v * j (t+v)) := by
  obtain ⟨A,hA⟩ := hj.bdd
  exact ki.mul_bdd (hj.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun v => hA (t+v))

theorem past_formula (a t : ℝ) (j : ℝ → ℝ) :
    past a j t = exp (-a*t) * ∫ s in Iic t, exp (a*s) * j s := by
  rw [← integral_indicator measurableSet_Iic, ← integral_add_left_eq_self _ t,
    ← integral_const_mul]
  unfold past future leftKernel
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [indicator, mem_Iic, add_le_iff_nonpos_right]
  by_cases h : v ≤ 0
  · simp only [h, if_true]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  · simp [h]

theorem past_deriv {a : ℝ} {j : ℝ → ℝ} (ha : 0 < a) (hj : Test j) (t : ℝ) :
    HasDerivAt (past a j) (j t - a * past a j t) t := by
  let f := fun s => exp (a*s) * j s
  have fc : Continuous f := by unfold f; exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hj.cont
  have fi (x : ℝ) : IntegrableOn f (Iic x) := by
    obtain ⟨A,hA⟩ := hj.bdd
    exact Integrable.mul_bdd (integrableOn_exp_mul_Iic ha x) hj.cont.aestronglyMeasurable
      (Eventually.of_forall hA)
  have fi' : HasDerivAt (fun x => ∫ s in Iic x, f s) (f t) t := by
    have eq : (fun x => ∫ s in Iic x, f s) =
        fun x => (∫ s in (0:ℝ)..x, f s) + ∫ s in Iic 0, f s := by
      funext x
      exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic (fi 0) (fi x))
    rw [eq]
    exact (intervalIntegral.integral_hasDerivAt_right (fc.intervalIntegrable 0 t)
      fc.stronglyMeasurable.stronglyMeasurableAtFilter fc.continuousAt).add_const _
  have ep : exp (-a*t) * exp (a*t) = 1 := by
    rw [← exp_add, show -a*t+a*t = 0 by ring, exp_zero]
  have form : past a j = fun x => exp (-a*x) * ∫ s in Iic x, f s :=
    funext fun x => past_formula a x j
  rw [form]
  convert! (((hasDerivAt_id' t).const_mul (-a)).exp.mul fi') using 1
  change j t - a * (exp (-a*t) * ∫ s in Iic t, f s) =
     exp (-a*t) * (-a*1) * (∫ s in Iic t, f s) + exp (-a*t) * (exp (a*t) * j t)
  rw [← mul_assoc (exp (-a*t)) (exp (a*t)), ep]
  ring

theorem past_test {a : ℝ} {j : ℝ → ℝ} (ha : 0 < a) (hj : Test j) : Test (past a j) := by
  have ki := left_int ha
  refine ⟨continuous_iff_continuousAt.mpr fun t => (past_deriv ha hj t).continuousAt, ?_, ?_⟩
  · let F (p : ℝ × ℝ) := leftKernel a p.1 * j (p.2+p.1)
    have fm : Measurable F := by
      have k : Measurable (leftKernel a) :=
        (measurable_const.mul measurable_id).exp.indicator measurableSet_Iic
      exact (k.comp measurable_fst).mul (hj.cont.measurable.comp (measurable_snd.add measurable_fst))
    have fi : Integrable F (volume.prod volume) := by
      apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall fun v => (hj.int.comp_add_right v).const_mul (leftKernel a v), ?_⟩
      have eq : (fun v => ∫ t, ‖F (v,t)‖) = fun v => ‖leftKernel a v‖ * ∫ t, ‖j t‖ := by
        funext v
        unfold F
        simp only [norm_mul]
        rw [integral_const_mul, integral_add_right_eq_self (fun t => ‖j t‖) v]
      rw [eq]
      exact ki.norm.mul_const _
    exact fi.integral_prod_right
  · obtain ⟨A,hA⟩ := hj.bdd
    refine ⟨∫ v, ‖leftKernel a v‖ * A, fun t => ?_⟩
    unfold past future
    refine norm_integral_le_of_norm_le (ki.norm.mul_const A) ?_
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

theorem logKernel_split (v : ℝ) :
    logKernel v = 1/4 * leftKernel (15/11) v - 15/16 * leftKernel (4/11) v +
      kernel v + 15/16 * exp (4/11*v) := by
  by_cases h : v ≤ 0
  · simp [logKernel, leftKernel, kernel, indicator, h, not_lt.mpr h]
  · have e : exp (15/11*v) * radius v = exp (4/11*v) := by
      rw [radius, ← exp_add]; congr 1; ring
    simp only [logKernel, leftKernel, kernel, indicator, mem_Iic, mem_Ioi, h,
      lt_of_not_ge h, if_true, if_false, raw, remainder]
    linarith only [e]

theorem log_balance {j : ℝ → ℝ} (hj : Test j) (hm : 0 < moment (4/11) j) (t : ℝ) :
    future logKernel j t = 1/4 * past (15/11) j t - 15/16 * past (4/11) j t +
      future kernel j t + 15/16 * exp (-(4/11)*t) * moment (4/11) j := by
  let F := fun s => exp (4/11*s) * j s
  have fi : Integrable F := Integrable.of_integral_ne_zero hm.ne'
  have pi := (hj.action (left_int (by norm_num : (0:ℝ) < 15/11)) t).const_mul (1/4 : ℝ)
  have qi := (hj.action (left_int (by norm_num : (0:ℝ) < 4/11)) t).const_mul (15/16 : ℝ)
  have ki := hj.action kernel_bound.1 t
  let c := 15/16 * exp (-(4/11)*t)
  have mi := (fi.comp_add_left t).const_mul c
  have eq : (fun v => logKernel v * j (t+v)) = fun v =>
      1/4 * (leftKernel (15/11) v * j (t+v)) - 15/16 * (leftKernel (4/11) v * j (t+v)) +
      kernel v * j (t+v) + c * F (t+v) := by
    funext v
    have e : exp (4/11*v) = exp (-(4/11)*t) * exp (4/11*(t+v)) := by
      rw [← exp_add]; congr 1; ring
    rw [logKernel_split, e]
    unfold c F
    ring
  unfold past future
  have ip : Integrable (fun v => 1/4 * (leftKernel (15/11) v * j (t+v)) -
      15/16 * (leftKernel (4/11) v * j (t+v))) := pi.sub qi
  have it : Integrable (fun v => 1/4 * (leftKernel (15/11) v * j (t+v)) -
      15/16 * (leftKernel (4/11) v * j (t+v)) + kernel v * j (t+v)) := ip.add ki
  rw [eq, integral_add it mi, integral_add ip ki, integral_sub pi qi,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_add_left_eq_self F t]
  rfl

/-- A single integral equation with the full kernel. -/
structure LogProfile (u j : ℝ → ℝ) : Prop where
  regular : Test j
  range_u : ∀ t, 0 ≤ u t ∧ u t ≤ 3
  quad : ∀ t, j t = exp (-(49/44)*t) * u t ^ 2 / 4
  mellin : 0 < moment (4/11) j
  balance : ∀ t, Gamma (7/4) * (exp (-(49/44)*t) * u t) = future logKernel j t

theorem LogProfile.toModel {u j : ℝ → ℝ} (m : LogProfile u j) :
    Model u j (past (15/11) j) (past (4/11) j) :=
  ⟨m.regular, past_test (by norm_num) m.regular, past_test (by norm_num) m.regular,
    past_deriv (by norm_num) m.regular, past_deriv (by norm_num) m.regular,
    m.range_u, m.quad, m.mellin, fun t => (m.balance t).trans (log_balance m.regular m.mellin t)⟩

/-- At most one log profile for any given positive mass. -/
theorem log_profile_unique {u j v g : ℝ → ℝ}
    (m : LogProfile u j) (n : LogProfile v g)
    (mass : moment (27/44) j = moment (27/44) g) (pos : 0 < moment (27/44) g) :
    j = g ∧ u = v :=
  uniqueness m.toModel n.toModel mass pos

end
end QuarterComparison

#print axioms QuarterComparison.past_deriv
#print axioms QuarterComparison.past_test
#print axioms QuarterComparison.logKernel_split
#print axioms QuarterComparison.log_balance
#print axioms QuarterComparison.log_profile_unique

/-!
# Injectivity of the weighted Bernstein transform on the positive half-line

The finite measure used in the proof is obtained by multiplying the
density by (1 - exp(-x)) x^(1/4).  Thus no differentiability in the
Laplace variable and no moment above one is needed for injectivity.
-/

open MeasureTheory Set Filter Real Topology Function
open Bio.smoluchowski_self_similar_uniqueness

namespace QuarterComparison
noncomputable section

theorem laplace_integer_injective {f : ℝ → ℝ} (fi : IntegrableOn f (Ioi 0))
    (h : ∀ n : ℕ, (∫ x in Ioi (0:ℝ), exp (-x)^n * f x) = 0) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), f x = 0 := by
  have poly (p : Polynomial ℝ) :
      IntegrableOn (fun x : ℝ => p.eval (exp (-x)) * f x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), p.eval (exp (-x)) * f x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, add_mul]
      refine ⟨Integrable.add hp.1 hq.1, ?_⟩
      rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]
    | monomial n a =>
      have ni : IntegrableOn (fun x : ℝ => exp (-x)^n * f x) (Ioi 0) := by
        apply Integrable.bdd_mul (c := 1) fi
          ((Real.continuous_exp.comp continuous_id.neg).pow n).aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        change ‖exp (-x)^n‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx)))
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      exact ⟨Integrable.const_mul ni _, by rw [integral_const_mul, h, mul_zero]⟩
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable fi)
  intro g hg hs
  obtain ⟨B,hB⟩ := hs.isCompact.bddAbove
  let L := B+1
  have gz (x : ℝ) (hx : L ≤ x) : g x = 0 := by
    by_contra hn
    have h' : x ≤ B := hB (subset_tsupport g hn)
    unfold L at hx
    linarith
  let G (s : ℝ) := g (-log (max (exp (-L)) s))
  have gc : Continuous G := by
    have nn (s : ℝ) : max (exp (-L)) s ≠ 0 := ((exp_pos _).trans_le (le_max_left _ s)).ne'
    exact hg.continuous.comp ((continuous_const.max continuous_id).log nn).neg
  have eq (x : ℝ) : G (exp (-x)) = g x := by
    unfold G
    rcases le_total x L with hh|hh
    · rw [max_eq_right (exp_le_exp.mpr (neg_le_neg hh)), log_exp, neg_neg]
    · rw [max_eq_left (exp_le_exp.mpr (neg_le_neg hh)), log_exp, neg_neg,
        gz L le_rfl, gz x hh]
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hg.continuous
  have gi : IntegrableOn (fun x => g x * f x) (Ioi 0) :=
    Integrable.bdd_mul fi hg.continuous.aestronglyMeasurable (Eventually.of_forall hA)
  simp only [smul_eq_mul]
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let N := ∫ x in Ioi (0:ℝ), ‖f x‖
  have n0 : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  let d := ε / (N+1)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G gc.continuousOn d dp
  have cmp : ‖∫ x in Ioi (0:ℝ), g x*f x - p.eval (exp (-x))*f x‖ ≤
      ∫ x in Ioi (0:ℝ), d*‖f x‖ := by
    refine norm_integral_le_of_norm_le ((Integrable.norm fi).const_mul d) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have lb : exp (-x) ∈ Icc (0:ℝ) 1 :=
      ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx))⟩
    have small := hp _ lb
    rw [eq, abs_sub_comm] at small
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (g x - _)]
    exact mul_le_mul_of_nonneg_right small.le (norm_nonneg _)
  rw [integral_sub gi (poly p).1, (poly p).2, sub_zero, integral_const_mul] at cmp
  have a : d*(N+1) = ε := div_mul_cancel₀ _ (by positivity)
  change _ ≤ d*N at cmp
  linarith

def cut (f : ℝ → ℝ) (q x : ℝ) := (1-exp (q*(-x))) * weighted f x
def U (f : ℝ → ℝ) (q : ℝ) := ∫ x in Ioi 0, cut f q x
def logU (f : ℝ → ℝ) (t : ℝ) := exp (-(1/4)*t) * U f (exp t)

theorem cut_integrable {f : ℝ → ℝ} (fi : IntegrableOn (fun x => x * f x) (Ioi 0))
    {q : ℝ} (hq : 0 ≤ q) : IntegrableOn (cut f q) (Ioi 0) := by
  let b (x : ℝ) := ((1 - exp (q*(-x))) * x^((1:ℝ)/4)) / x
  have bm : Measurable b := by unfold b; fun_prop (disch := intros; norm_num)
  have bd : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖b x‖ ≤ q+1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0 < x := hx
    have pos : 0 ≤ 1 - exp (q*(-x)) := sub_nonneg.mpr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq (by linarith)))
    unfold b
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ xp]
    rcases le_total x 1 with xu|xl
    · have s := Real.rpow_le_one xp.le xu (show (0:ℝ) ≤ 1/4 by norm_num)
      have a : 1 - exp (q*(-x)) ≤ q*x := by linarith [add_one_le_exp (q*(-x))]
      linarith [mul_le_mul_of_nonneg_left s pos]
    · have s : x ^ ((1:ℝ)/4) ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le xl (show (1:ℝ)/4 ≤ 1 by norm_num)
      have a := mul_le_mul_of_nonneg_right
        (show 1 - exp (q*(-x)) ≤ 1 by linarith [exp_pos (q*(-x))])
        (Real.rpow_nonneg xp.le ((1:ℝ)/4))
      linarith [mul_nonneg hq xp.le]
  have bi : IntegrableOn (fun x => b x * (x*f x)) (Ioi 0) :=
    Integrable.bdd_mul fi bm.aestronglyMeasurable bd
  apply bi.congr_fun _ measurableSet_Ioi
  intro x hx
  have xp : 0 < x := hx
  simp only [cut, weighted, b]
  field_simp

theorem U_increment {f : ℝ → ℝ} (fi : IntegrableOn (fun x => x * f x) (Ioi 0)) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), exp (-x)^n * cut f 1 x) = U f (n+1) - U f n ∧
    IntegrableOn (fun x => exp (-x)^n * cut f 1 x) (Ioi 0) := by
  have eq : (fun x => exp (-x)^n * cut f 1 x) = fun x => cut f (n+1) x - cut f n x := by
    funext x
    unfold cut
    rw [add_mul, one_mul, exp_add, exp_nat_mul]
    ring
  rw [eq]
  have a := cut_integrable fi (q := n+1) (by positivity)
  have b := cut_integrable fi (q := n) (by positivity)
  exact ⟨integral_sub a b, Integrable.sub a b⟩

theorem logU_injective {f g : ℝ → ℝ}
    (fi : IntegrableOn (fun x => x*f x) (Ioi 0)) (gi : IntegrableOn (fun x => x*g x) (Ioi 0))
    (eq : logU f = logU g) : f =ᵐ[volume.restrict (Ioi 0)] g := by
  have same (q : ℝ) (hq : 0 ≤ q) : U f q = U g q := by
    rcases hq.eq_or_lt with h|h
    · rw [← h]
      simp [U, cut]
    have e := congrFun eq (log q)
    unfold logU at e
    rw [exp_log h] at e
    exact mul_left_cancel₀ (exp_pos _).ne' e
  have di := Integrable.sub (cut_integrable fi (q := 1) (by norm_num))
    (cut_integrable gi (q := 1) (by norm_num))
  have vanish : ∀ᵐ x ∂volume.restrict (Ioi 0), cut f 1 x - cut g 1 x = 0 := by
    apply laplace_integer_injective (f := fun x => cut f 1 x - cut g 1 x) di
    intro n
    simp_rw [mul_sub]
    rw [integral_sub (U_increment fi n).2 (U_increment gi n).2,
        (U_increment fi n).1, (U_increment gi n).1, same _ (by positivity), same _ (by positivity)]
    ring
  filter_upwards [vanish, ae_restrict_mem measurableSet_Ioi] with x hz hx
  have xp : 0 < x := hx
  have cn : 0 < 1 - exp (1*(-x)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos xp ((1:ℝ)/4)).ne'
    (mul_left_cancel₀ cn.ne' (sub_eq_zero.mp hz))

end
end QuarterComparison

#print axioms QuarterComparison.laplace_integer_injective
#print axioms QuarterComparison.cut_integrable
#print axioms QuarterComparison.U_increment
#print axioms QuarterComparison.logU_injective

/-!
# Reduction of the exact quarter-power claim

The remaining premise is about one profile. It has no comparison or
uniqueness hypothesis. See the proof note for its mathematical derivation.
-/

namespace QuarterComparison
noncomputable section

open MeasureTheory Set Real
open Bio.smoluchowski_self_similar_uniqueness

def logJ (f : ℝ → ℝ) (t : ℝ) := exp (-(49/44)*t) * logU f t ^ 2 / 4

/-- The four single-profile estimates and the mass formula. -/
structure ImageLaws (M : ℝ) (f : ℝ → ℝ) : Prop where
  regular : Test (logJ f)
  bound : ∀ t, 0 ≤ logU f t ∧ logU f t ≤ 3
  mellin : 0 < moment (4/11) (logJ f)
  balance : ∀ t, Gamma (7/4) * (exp (-(49/44)*t) * logU f t) = future logKernel (logJ f) t
  mass : moment (27/44) (logJ f) = M

theorem ImageLaws.asLog {M : ℝ} {f : ℝ → ℝ} (i : ImageLaws M f) :
    LogProfile (logU f) (logJ f) :=
  ⟨i.regular, i.bound, fun _ => rfl, i.mellin, i.balance⟩

theorem reduction
    (laws : ∀ M : ℝ, 0 < M → ∀ f : ℝ → ℝ, IsProfile M f → ImageLaws M f) :
    ∀ M : ℝ, 0 < M → ∀ f g : ℝ → ℝ, IsProfile M f → IsProfile M g →
      f =ᵐ[volume.restrict (Ioi 0)] g := by
  intro M pos f g pf pg
  have a := laws M pos f pf
  have b := laws M pos g pg
  have z := log_profile_unique a.asLog b.asLog (a.mass.trans b.mass.symm) (b.mass.symm ▸ pos)
  exact logU_injective pf.2.1 pg.2.1 z.2

end
end QuarterComparison
#print axioms QuarterComparison.reduction
