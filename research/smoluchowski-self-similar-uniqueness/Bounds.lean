import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact bounds for the conditional transform argument. The comparison of
profiles, Fubini steps and Fourier estimate are in the accompanying note.
This file checks the real-variable constants, independently of the profile statement. -/

namespace QuarterBounds

/-- Polynomial used to majorize the scalar transform kernel. -/
theorem polynomial (x : ℝ) (hx : 0 ≤ x) (ht : x ≤ 4/3) :
    (2-x)*x^3*(60-10*x^4+x^8) ≤ 60+x^8 := by
  rcases le_total x 1 with h | h
  · have a : (2-x)*x^3 ≤ 1 := by
      have h1 : 0 ≤ (1-x)^2 := sq_nonneg _
      have h2 : x^2 ≤ 1 := by nlinarith
      calc
        _ = ((2-x)*x)*x^2 := by ring
        _ ≤ 1*1 := mul_le_mul (by nlinarith) h2 (sq_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have b : 0 ≤ (2-x)*x^3 := mul_nonneg (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (show 60-10*x^4+x^8 ≤ 60+x^8 by linarith [show 0 ≤ x^4 by positivity]) b).trans
      (by simpa using mul_le_mul_of_nonneg_right a (show 0 ≤ 60+x^8 by positivity))
  · let t := x-1
    have t0 : 0 ≤ t := sub_nonneg.mpr h
    have t1 : t ≤ 1/2 := by unfold t; linarith
    have t2 := pow_le_pow_left₀ t0 t1 2
    have t3 := pow_le_pow_left₀ t0 t1 3
    have low : 0 ≤ 10 - 62*t + 124*t^2 := by nlinarith [sq_nonneg (4*t-1)]
    have mid : 0 ≤ 206-35*t-216*t^2-112*t^3 := by linarith
    apply sub_nonneg.mp
    calc
      0 ≤ (10-62*t+124*t^2) + t^3*(206-35*t-216*t^2-112*t^3) +
        t^7*(80+156*t+110*t^2+44*t^3+10*t^4+t^5) :=
        add_nonneg (add_nonneg low (mul_nonneg (by positivity) mid)) (by positivity)
      _ = _ := by unfold t; ring

/-- The scalar tangent inequality given the elementary coth lower bound. -/
theorem tangent {x θ : ℝ} (hx : 0 < x) (hθ : 0 ≤ θ) (ho : θ ≤ 1)
    (hl : 1 - x^4 / 2 + 5*x^8/(60+x^8) ≤ θ) :
    (1-θ)/x + θ/2 ≤ 3/4 := by
  rw [← le_sub_iff_add_le, div_le_iff₀ hx]
  rcases le_total (4/3) x with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 3/4-θ/2 by linarith)]
  · have b : (2-x)*(1-θ) ≤ x/2 := by
      have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) (show 0 ≤ 2-x by linarith)
      refine h₁.trans ?_
      have m := mul_le_mul_of_nonneg_left (polynomial x hx.le h) hx.le
      field_simp
      linarith
    linarith

open Real Set

private theorem from_deriv {f d : ℝ → ℝ} (z : f 0 = 0)
    (fd : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, 0 ≤ x → 0 ≤ d x)
    (y : ℝ) (hy : 0 ≤ y) : 0 ≤ f y := by
  have m : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).hasDerivWithinAt)
      (fun x hx => hd x (interior_subset hx))
  simpa [z] using m (show (0 : ℝ) ∈ Ici 0 by simp) (show y ∈ Ici 0 from hy) hy

/-- Three derivatives establish a lower rational bound on y coth(y). -/
theorem hyperbolic {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (15*y+y^3)*cosh y-(15+6*y^2)*sinh y := by
  have h₁ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x := by
    apply from_deriv (f := fun t => t*cosh t-sinh t) (d := fun t => t*sinh t)
      (by simp) _ (fun t ht => mul_nonneg ht (sinh_nonneg_iff.mpr ht)) _ hx
    intro t
    convert! ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    ring
  have h₂ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (3+x^2)*sinh x - 3*x*cosh x := by
    apply from_deriv (f := fun t => (3+t^2)*sinh t - 3*t*cosh t)
      (d := fun t => t*(t*cosh t-sinh t)) (by simp) _
      (fun t ht => mul_nonneg ht (h₁ t ht)) _ hx
    intro t
    have h := hasDerivAt_id' t
    convert! ((((h.pow 2).const_add 3).mul (hasDerivAt_sinh t))).sub
      ((h.const_mul 3).mul (hasDerivAt_cosh t)) using 1
    simp only [Pi.pow_apply]
    ring
  apply from_deriv (f := fun t => (15*t+t^3)*cosh t-(15+6*t^2)*sinh t)
    (d := fun t => t*((3+t^2)*sinh t-3*t*cosh t)) (by simp) _
    (fun t ht => mul_nonneg ht (h₂ t ht)) _ hy
  intro t
  have h := hasDerivAt_id' t
  convert! (((h.const_mul 15).add (h.pow 3)).mul (hasDerivAt_cosh t)).sub
    ((((h.pow 2).const_mul 6).const_add 15).mul (hasDerivAt_sinh t)) using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  ring

theorem theta_lower {y : ℝ} (hy : 0 < y) :
    1 - (2*y)/2 + 5*(2*y)^2/(60+(2*y)^2) ≤ (2*y)/(exp (2*y)-1) := by
  have hs := sinh_pos_iff.mpr hy
  have eq : exp (2*y)-1 = 2*sinh y * exp y := by
    rw [sinh_eq, two_mul y, exp_add, exp_neg]
    field_simp
  have iden : (2*y)/(exp (2*y)-1) = y*cosh y/sinh y-y := by
    rw [eq]
    have hcs : cosh y - sinh y = (exp y)⁻¹ := by
      rw [cosh_eq, sinh_eq, exp_neg]
      ring
    rw [sub_eq_iff_eq_add.mp hcs]
    field_simp
    ring
  rw [iden]
  have h := hyperbolic hy.le
  field_simp
  linarith

/-- The complete pointwise estimate, with t = x^4. -/
theorem scalar_bound {x : ℝ} (hx : 0 < x) :
    (1 - x^4 / (exp (x^4) - 1))/x + (x^4 / (exp (x^4) - 1))/2 ≤ 3/4 := by
  have h : 0 < exp (x^4) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  apply tangent hx (by positivity)
  · rw [div_le_iff₀ h]
    linarith [add_one_le_exp (x^4)]
  · have h' := theta_lower (y := x^4/2) (by positivity)
    rw [show 2*(x^4/2) = x^4 by ring, show (x^4)^2 = x^8 by ring] at h'
    exact h'

/-- Comparison in logarithmic transform coordinates. The quantitative
hypothesis is what integration of scalar_bound gives for v(t)=U(exp t) exp(-t/4). -/
theorem transform_barrier {v v' : ℝ → ℝ} (der : ∀ t, HasDerivAt v (v' t) t)
    (ineq : ∀ t, v' t ≤ 5/4 * v t - (v t)^2/2)
    (start : ∀ t, ∃ s ≤ t, v s ≤ 5/2) (t : ℝ) : v t ≤ 5/2 := by
  let F (s : ℝ) := exp (5/4*s)*(v s - 5/2)
  have hF (s : ℝ) : HasDerivAt F (exp (5/4*s)*(5/4*(v s-5/2)+v' s)) s := by
    convert! ((hasDerivAt_id' s).const_mul (5/4 : ℝ)).exp.mul
      ((der s).sub_const (5/2 : ℝ)) using 1
    ring
  have anti : Antitone F := by
    apply antitone_of_hasDerivAt_nonpos hF
    intro s
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith [ineq s, sq_nonneg (v s - 5/2)])
  obtain ⟨s, hst, hs⟩ := start t
  have h : F t ≤ 0 := (anti hst).trans
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hs))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (exp_pos _))

/-- Upper bound for the real part of the Fourier multiplier. z is squared frequency. -/
theorem multiplier {z : ℝ} (hz : 0 ≤ z) :
    36/143 - (1/4)*(15/64)/((15/64)^2+z) +
        (15/16)*(79/64)/((79/64)^2+z) ≤ 29/40 := by
  have h : 0 ≤ (11087872*z - 4118269)^2 := sq_nonneg _
  field_simp
  linarith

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

/-- The energy inequality forces the squared norm of the transform to vanish. -/
theorem energy_zero {N : ℝ} (hn : 0 ≤ N)
    (he : Real.Gamma (7/4) * (4/5 * N) ≤ 29/40 * N) : N = 0 := by
  by_contra hne
  have hn' : 0 < N := lt_of_le_of_ne hn (Ne.symm hne)
  linarith [mul_lt_mul_of_pos_right gamma_lower hn']

end QuarterBounds

#print axioms QuarterBounds.polynomial
#print axioms QuarterBounds.tangent
#print axioms QuarterBounds.multiplier
#print axioms QuarterBounds.gamma_lower
#print axioms QuarterBounds.energy_zero

#print axioms QuarterBounds.scalar_bound
#print axioms QuarterBounds.transform_barrier
