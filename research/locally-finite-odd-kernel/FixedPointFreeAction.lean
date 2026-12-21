import Mathlib
import Target

namespace KleinFourReduction

variable {A K : Type*} [Group A] [CommGroup K] (φ : K →* MulAut A)

private theorem periodic_semidirectProduct [Finite K]
    (hA : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a ^ n = 1) :
    ∀ x : SemidirectProduct A K φ, ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  intro x
  let n := orderOf x.right
  have hn : 0 < n := orderOf_pos x.right
  have hRight : (x ^ n).right = 1 := by
    change SemidirectProduct.rightHom (x ^ n) = _
    rw [map_pow, SemidirectProduct.rightHom_eq_right]
    exact pow_orderOf_eq_one x.right
  have hLeft : x ^ n =
      SemidirectProduct.inl (φ := φ) (x ^ n).left := by
    ext
    · rfl
    · exact hRight
  obtain ⟨m, hm, hPow⟩ := hA (x ^ n).left
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [pow_mul, hLeft, ← map_pow, hPow, map_one]

private theorem centralizer_inr_eq_range
    (fixed : ∀ a : A, (∀ k : K, φ k a = a) → a = 1) :
    Subgroup.centralizer ((SemidirectProduct.inr (φ := φ)).range :
      Set (SemidirectProduct A K φ)) = SemidirectProduct.inr.range := by
  ext x
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    have hFixed (k : K) : φ k x.left = x.left := by
      have hComm := h (SemidirectProduct.inr k) ⟨k, rfl⟩
      simpa using congrArg SemidirectProduct.left hComm
    refine ⟨x.right, ?_⟩
    ext
    · exact (fixed x.left hFixed).symm
    · rfl
  · rintro ⟨k, rfl⟩ _ ⟨j, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm j k]

private theorem not_locallyFinite_of_injective_fg
    {E : Type*} [Group E] [Infinite A] [Group.FG A]
    (i : A →* E) (hi : Function.Injective i) : ¬locallyFiniteGroup E := by
  intro hLocal
  obtain ⟨S, hS, hFinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  have hFiniteClosure : Finite (Subgroup.closure (i '' S)) := hLocal _ (hFinite.image i)
  have hMap : (⊤ : Subgroup A).map i = Subgroup.closure (i '' S) := by
    rw [← hS, MonoidHom.map_closure]
  let intoClosure (a : A) : Subgroup.closure (i '' S) :=
    ⟨i a, hMap ▸ Subgroup.mem_map.mpr ⟨a, Subgroup.mem_top a, rfl⟩⟩
  have hInjective : Function.Injective intoClosure := fun _ _ h =>
    hi (congrArg Subtype.val h)
  let finiteA : Finite A := Finite.of_injective intoClosure hInjective
  exact not_finite A

universe u

/-- An action of a Klein four group with trivial common fixed subgroup on an infinite
finitely generated periodic group would give a counterexample to Shlëpkin's question. -/
theorem periodic_fixed_point_free_action_suffices
    (A : Type u) [Group A] [Infinite A] [Group.FG A]
    (periodicA : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a ^ n = 1)
    (K : Type u) [CommGroup K] (cardK : Nat.card K = 4) (noncyclicK : ¬IsCyclic K)
    (action : K →* MulAut A) (fixed : ∀ a : A, (∀ k : K, action k a = a) → a = 1) :
    ¬wishpool_target_prop.{u} := by
  intro hTarget
  let finiteK : Finite K := Nat.finite_of_card_ne_zero (by simp [cardK])
  let E := SemidirectProduct A K action
  let j : K →* E := SemidirectProduct.inr
  let H := j.range
  let equivH : K ≃* H := MonoidHom.ofInjective SemidirectProduct.inr_injective
  have cardH : Nat.card H = 4 := (Nat.card_congr equivH.toEquiv.symm).trans cardK
  have noncyclicH : ¬IsCyclic H := fun h => noncyclicK (equivH.symm.isCyclic.mp h)
  have hH : Subgroup.centralizer (H : Set E) = H := centralizer_inr_eq_range action fixed
  have hFinite := hTarget E (periodic_semidirectProduct action periodicA)
    ⟨H, cardH, noncyclicH, hH⟩
  exact not_locallyFinite_of_injective_fg
    (SemidirectProduct.inl (φ := action)) SemidirectProduct.inl_injective hFinite

end KleinFourReduction

#print axioms KleinFourReduction.periodic_fixed_point_free_action_suffices
