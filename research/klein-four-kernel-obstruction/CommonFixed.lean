import Mathlib.Algebra.Group.Equiv.Defs

/-- Two commuting involutive additive automorphisms of a nontrivial elementary
abelian two-group have a common fixed point different from zero. -/
theorem kleinFour_common_fixed {M : Type*} [AddCommGroup M] [Nontrivial M]
    (a b : M ≃+ M) (two : ∀ x : M, x + x = 0)
    (aa : Function.Involutive a) (bb : Function.Involutive b)
    (commutes : Function.Commute a b) :
    ∃ v : M, v ≠ 0 ∧ a v = v ∧ b v = v := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have existsFixed : ∃ y : M, y ≠ 0 ∧ a y = y := by
    by_cases fixed : a x = x
    · exact ⟨x, hx, fixed⟩
    · refine ⟨a x + x, ?_, ?_⟩
      · intro hz
        apply fixed
        calc
          a x = (a x + x) + x := by rw [add_assoc, two, add_zero]
          _ = x := by rw [hz, zero_add]
      · rw [map_add, aa, add_comm x (a x)]
  obtain ⟨y, hy, fixedA⟩ := existsFixed
  by_cases fixedB : b y = y
  · exact ⟨y, hy, fixedA, fixedB⟩
  · refine ⟨b y + y, ?_, ?_, ?_⟩
    · intro hz
      apply fixedB
      calc
        b y = (b y + y) + y := by rw [add_assoc, two, add_zero]
        _ = y := by rw [hz, zero_add]
    · rw [map_add, commutes y, fixedA]
    · rw [map_add, bb, add_comm y (b y)]

#print axioms kleinFour_common_fixed
