import Statements.«smoluchowski-self-similar-uniqueness»

/- Review of lefttosolve-bio/left-to-solve-biology PR 90 at
   3db9655dfc6698e8e92a878169a7d8cd90ba4a9f. This refutes only that
   encoding. The two functions coincide on every physical size. -/
open MeasureTheory Set Filter Topology
open Bio.smoluchowski_self_similar_uniqueness

theorem neg_pr90 : ¬ (type_of% @Bio.smoluchowski_self_similar_uniqueness.statement) := by
  intro claim
  obtain ⟨f, ⟨⟨hpos, hd, hi, he⟩, hm⟩, hu⟩ := claim 1 1 one_pos one_pos
  let g : ℝ → ℝ := fun x => if x < 0 then f x + 1 else f x
  have eq (x : ℝ) (hx : 0 ≤ x) : g x = f x := if_neg (not_lt.mpr hx)
  have eq' : EqOn g f (Ioi (0 : ℝ)) := fun x hx => eq x (le_of_lt hx)
  have same (x : ℝ) (hx : 0 < x) : g =ᶠ[𝓝 x] f :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) eq'
  have hp : Profile 1 g := by
    refine ⟨fun x hx => by rw [eq x hx.le]; exact hpos x hx, hd.congr eq', ?_, ?_⟩
    · intro m
      apply (hi m).congr_fun _ measurableSet_Ioi
      intro y hy
      simp only [eq' hy]
    · intro x hx
      have gain :
          (∫ y in Icc 0 x, Kfun y (x-y) * g y * g (x-y)) =
            ∫ y in Icc 0 x, Kfun y (x-y) * f y * f (x-y) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        simp only [eq y hy.1, eq (x-y) (sub_nonneg.mpr hy.2)]
      have loss : (∫ y in Ioi 0, Kfun x y * g y) = ∫ y in Ioi 0, Kfun x y * f y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        simp only [eq' hy]
      rw [(same x hx).deriv_eq, eq x hx.le, gain, loss]
      exact he x hx
  have mass : (∫ x in Ioi 0, x * g x) = 1 := by
    rw [← hm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [eq' hx]
  have bad := congrFun (hu g ⟨hp, mass⟩) (-1)
  simp [g] at bad

#print axioms neg_pr90
