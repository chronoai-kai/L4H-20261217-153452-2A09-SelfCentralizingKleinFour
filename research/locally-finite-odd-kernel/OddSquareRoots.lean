import Mathlib

namespace OddPeriodic

variable {G : Type*} [Group G]

/-- In a group in which every element has finite odd order, square roots exist uniquely. -/
theorem square_bijective (oddOrder : ∀ x : G, Odd (orderOf x)) :
    Function.Bijective (fun x : G => x ^ 2) := by
  have recover (x : G) : (x ^ 2) ^ (orderOf x / 2 + 1) = x := by
    obtain ⟨k, hk⟩ := oddOrder x
    have hexp : 2 * (orderOf x / 2 + 1) = orderOf x + 1 := by omega
    rw [← pow_mul, hexp, pow_succ, pow_orderOf_eq_one, one_mul]
  constructor
  · intro x y equal
    change x ^ 2 = y ^ 2 at equal
    have sameOrder : orderOf x = orderOf y := by
      rw [← (oddOrder x).coprime_two_right.orderOf_pow,
        ← (oddOrder y).coprime_two_right.orderOf_pow, equal]
    calc
      x = (x ^ 2) ^ (orderOf x / 2 + 1) := (recover x).symm
      _ = (y ^ 2) ^ (orderOf y / 2 + 1) := by rw [equal, sameOrder]
      _ = y := recover y
  · intro x
    refine ⟨x ^ (orderOf x / 2 + 1), ?_⟩
    change (x ^ (orderOf x / 2 + 1)) ^ 2 = x
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact recover x

/-- The sandwich equation used to recover the factorization has a unique solution. -/
theorem sandwich_existsUnique (oddOrder : ∀ x : G, Odd (orderOf x)) (x y : G) :
    ∃! t : G, t * x⁻¹ * t = y := by
  obtain ⟨injective, surjective⟩ := square_bijective oddOrder
  obtain ⟨s, hs⟩ := surjective (y * x⁻¹)
  change s ^ 2 = y * x⁻¹ at hs
  have target (t : G) : (t * x⁻¹) ^ 2 * x = t * x⁻¹ * t := by
    calc
      (t * x⁻¹) ^ 2 * x = ((t * x⁻¹) * t) * (x⁻¹ * x) := by simp only [pow_two, mul_assoc]
      _ = t * x⁻¹ * t := by rw [inv_mul_cancel, mul_one]
  refine ⟨s * x, ?_, ?_⟩
  · change (s * x) * x⁻¹ * (s * x) = y
    rw [← target (s * x)]
    simp [hs, mul_assoc]
  · intro t ht
    have root : (t * x⁻¹) ^ 2 = s ^ 2 := by
      apply mul_right_cancel (b := x)
      rw [target, ht, hs, mul_assoc, inv_mul_cancel, mul_one]
    have eq : t * x⁻¹ = s := injective root
    calc
      t = (t * x⁻¹) * x := by simp [mul_assoc]
      _ = s * x := congrArg (fun z => z * x) eq

end OddPeriodic

#print axioms OddPeriodic.square_bijective

#print axioms OddPeriodic.sandwich_existsUnique
