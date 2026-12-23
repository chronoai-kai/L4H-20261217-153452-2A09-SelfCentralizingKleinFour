import OddSquareRoots

namespace OddPeriodic

variable {G : Type*} [Group G]

/-- On the fixed subgroup of a commuting automorphism, an involution with
trivial common fixed subgroup acts by inversion. -/
theorem inverts_fixed_of_no_common (oddOrder : ∀ x : G, Odd (orderOf x))
    (alpha delta : MulAut G) (square_alpha : ∀ x, alpha (alpha x) = x)
    (commute : ∀ x, delta (alpha x) = alpha (delta x))
    (common : ∀ x, alpha x = x → delta x = x → x = 1)
    {x : G} (fix_x : delta x = x) : alpha x = x⁻¹ := by
  obtain ⟨inj, onto⟩ := square_bijective oddOrder
  obtain ⟨d, hd⟩ := onto (x⁻¹ * alpha x)
  change d ^ 2 = x⁻¹ * alpha x at hd
  have alpha_d : alpha d = d⁻¹ := by
    apply inj
    change (alpha d)^2 = (d⁻¹)^2
    rw [← map_pow, hd, map_mul, map_inv, square_alpha, inv_pow, hd, mul_inv_rev, inv_inv]
  have delta_d : delta d = d := by
    apply inj
    change (delta d)^2 = d^2
    rw [← map_pow, hd, map_mul, map_inv, commute, fix_x]
  have alpha_x : alpha x = x * d^2 := by rw [hd]; group
  have is_one : x * d = 1 := common (x * d)
    (by rw [map_mul, alpha_x, alpha_d]; group)
    (by rw [map_mul, fix_x, delta_d])
  have eq : x = d⁻¹ := eq_inv_of_mul_eq_one_left is_one
  rw [eq, map_inv, alpha_d, inv_inv]

/-- The fixed subgroup on which a commuting involution acts without
nonidentity fixed points is abelian. -/
theorem commute_fixed_of_no_common (oddOrder : ∀ x : G, Odd (orderOf x))
    (alpha delta : MulAut G) (square_alpha : ∀ x, alpha (alpha x) = x)
    (commute : ∀ x, delta (alpha x) = alpha (delta x))
    (common : ∀ x, alpha x = x → delta x = x → x = 1)
    {x y : G} (hx : delta x = x) (hy : delta y = y) : Commute x y := by
  have hxy : delta (x * y) = x * y := by rw [map_mul, hx, hy]
  have ix := inverts_fixed_of_no_common oddOrder alpha delta square_alpha commute common hx
  have iy := inverts_fixed_of_no_common oddOrder alpha delta square_alpha commute common hy
  have ixy := inverts_fixed_of_no_common oddOrder alpha delta square_alpha commute common hxy
  have eq : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ := by
    rw [← mul_inv_rev, ← ixy, map_mul, ix, iy]
  show x * y = y * x
  simpa only [mul_inv_rev, inv_inv] using congrArg (fun z : G => z⁻¹) eq

private theorem inverts_beta_fixed (oddOrder : ∀ x : G, Odd (orderOf x))
    (alpha gamma : MulAut G) (alpha_sq : ∀ x, alpha (alpha x) = x)
    (commute : ∀ x, gamma (alpha x) = alpha (gamma x))
    (common : ∀ x, alpha x = x → gamma x = x → x = 1)
    {b : G} (beta_b : alpha (gamma b) = b) : alpha b = b⁻¹ := by
  let beta := gamma.trans alpha
  have beta_commutes (x : G) : beta (alpha x) = alpha (beta x) := by
    change alpha (gamma (alpha x)) = alpha (alpha (gamma x))
    rw [commute]
  have common_beta (x : G) (alpha_x : alpha x = x) (beta_x : beta x = x) : x = 1 := by
    apply common x alpha_x
    change alpha (gamma x) = x at beta_x
    simpa only [alpha_sq, alpha_x] using congrArg alpha beta_x
  exact inverts_fixed_of_no_common oddOrder alpha beta alpha_sq beta_commutes common_beta beta_b

/-- The three fixed subgroups of the Klein four action multiply onto the
odd-periodic group when the common fixed subgroup is trivial. -/
theorem three_fixed_factors (oddOrder : ∀ x : G, Odd (orderOf x))
    (alpha gamma : MulAut G)
    (alpha_sq : ∀ x, alpha (alpha x) = x)
    (gamma_sq : ∀ x, gamma (gamma x) = x)
    (commute : ∀ x, gamma (alpha x) = alpha (gamma x))
    (common : ∀ x, alpha x = x → gamma x = x → x = 1)
    (g : G) :
    ∃ a b c : G, alpha a = a ∧ alpha (gamma b) = b ∧ gamma c = c ∧ a * b * c = g := by
  obtain ⟨inj, onto⟩ := square_bijective oddOrder
  let x := (alpha g)⁻¹ * g
  have alpha_x : alpha x = x⁻¹ := by
    dsimp [x]
    rw [map_mul, map_inv, alpha_sq, mul_inv_rev, inv_inv]
  obtain ⟨t, ht, unique⟩ := sandwich_existsUnique oddOrder x (gamma x)
  have ht' : t * (gamma x)⁻¹ * t = x := by rw [← ht]; group
  have gamma_t : gamma t = t := unique _ (by
    have eq := congrArg gamma ht'
    simpa only [map_mul, map_inv, gamma_sq] using eq)
  obtain ⟨c, hc⟩ := onto t
  change c ^ 2 = t at hc
  have gamma_c : gamma c = c := by
    apply inj
    change (gamma c)^2 = c^2
    rw [← map_pow, hc, gamma_t]
  have alpha_c : alpha c = c⁻¹ :=
    inverts_fixed_of_no_common oddOrder alpha gamma alpha_sq commute common gamma_c
  have alpha_t : alpha t = t⁻¹ :=
    inverts_fixed_of_no_common oddOrder alpha gamma alpha_sq commute common gamma_t
  obtain ⟨b, hb⟩ := onto (c⁻¹ * x * c⁻¹)
  change b ^ 2 = c⁻¹ * x * c⁻¹ at hb
  have beta_x : alpha (gamma x) = t⁻¹ * x * t⁻¹ := by
    rw [← ht, map_mul, map_mul, map_inv, alpha_t, alpha_x, inv_inv]
  have beta_b : alpha (gamma b) = b := by
    apply inj
    change (alpha (gamma b))^2 = b^2
    rw [← map_pow, ← map_pow, hb]
    simp only [map_mul, map_inv, gamma_c, alpha_c, inv_inv, beta_x, ← hc]
    group
  have alpha_b : alpha b = b⁻¹ :=
    inverts_beta_fixed oddOrder alpha gamma alpha_sq commute common beta_b
  let a := g * (b * c)⁻¹
  refine ⟨a, b, c, ?_, beta_b, gamma_c, ?_⟩
  · have bx : x = c * b^2 * c := by rw [hb]; group
    have equation : g = alpha g * (c * b^2 * c) := by
      rw [← bx]
      dsimp [x]
      group
    dsimp [a]
    simp only [map_mul, map_inv, alpha_b, alpha_c]
    conv_rhs => rw [equation]
    group
  · dsimp [a]
    group

/-- Each group element has at most one ordered product of factors fixed by
the three indicated involutions. -/
theorem three_fixed_factors_unique (oddOrder : ∀ x : G, Odd (orderOf x))
    (alpha gamma : MulAut G)
    (alpha_sq : ∀ x, alpha (alpha x) = x)
    (commute : ∀ x, gamma (alpha x) = alpha (gamma x))
    (common : ∀ x, alpha x = x → gamma x = x → x = 1)
    {a b c a' b' c' : G}
    (fa : alpha a = a) (fb : alpha (gamma b) = b) (fc : gamma c = c)
    (fa' : alpha a' = a') (fb' : alpha (gamma b') = b') (fc' : gamma c' = c')
    (same : a * b * c = a' * b' * c') : a = a' ∧ b = b' ∧ c = c' := by
  let g := a * b * c
  let x := (alpha g)⁻¹ * g
  have recover (u v w : G) (fu : alpha u = u) (fv : alpha (gamma v) = v)
      (fw : gamma w = w) (hp : u * v * w = g) : x = w * v^2 * w := by
    have alpha_v := inverts_beta_fixed oddOrder alpha gamma alpha_sq commute common fv
    have alpha_w := inverts_fixed_of_no_common oddOrder alpha gamma alpha_sq commute common fw
    dsimp [x]
    rw [← hp]
    simp only [map_mul, fu, alpha_v, alpha_w, pow_two]
    group
  have solve (u v w : G) (fu : alpha u = u) (fv : alpha (gamma v) = v)
      (fw : gamma w = w) (hp : u * v * w = g) : w^2 * x⁻¹ * w^2 = gamma x := by
    have gamma_v : gamma v = v⁻¹ := by
      have eq := congrArg alpha fv
      rw [alpha_sq] at eq
      exact eq.trans (inverts_beta_fixed oddOrder alpha gamma alpha_sq commute common fv)
    rw [recover u v w fu fv fw hp]
    simp only [map_mul, map_pow, fw, gamma_v]
    group
  obtain ⟨t, _, unique⟩ := sandwich_existsUnique oddOrder x (gamma x)
  have inj := (square_bijective oddOrder).1
  have hc : c = c' := inj ((unique _ (solve a b c fa fb fc rfl)).trans
    (unique _ (solve a' b' c' fa' fb' fc' same.symm)).symm)
  have hb : b = b' := by
    apply inj
    change b^2 = b'^2
    have h := (recover a b c fa fb fc rfl).symm.trans (recover a' b' c' fa' fb' fc' same.symm)
    rw [← hc] at h
    exact mul_left_cancel (mul_right_cancel h)
  rw [← hb, ← hc] at same
  exact ⟨mul_right_cancel (mul_right_cancel same), hb, hc⟩

#print axioms inverts_fixed_of_no_common
#print axioms commute_fixed_of_no_common
#print axioms three_fixed_factors
#print axioms three_fixed_factors_unique

end OddPeriodic
