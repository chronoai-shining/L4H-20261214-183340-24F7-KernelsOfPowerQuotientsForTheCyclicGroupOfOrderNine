import Target

namespace PowerQuotient

abbrev Point := ZMod 3 × ZMod 3 × ZMod 3

def x : Equiv.Perm Point where
  toFun p := (p.1 + p.2.1, p.2.1 + p.2.2, p.2.2 + 1)
  invFun p :=
    (p.1 - (p.2.1 - (p.2.2 - 1)), p.2.1 - (p.2.2 - 1), p.2.2 - 1)
  left_inv := by decide
  right_inv := by decide

def y : Equiv.Perm Point where
  toFun p := (p.1, p.2.1 + p.2.2, p.2.2 + 2)
  invFun p := (p.1, p.2.1 - (p.2.2 - 2), p.2.2 - 2)
  left_inv := by decide
  right_inv := by decide

set_option maxRecDepth 2048 in
theorem x_pow_eq_one (g : ZMod 9) : x ^ g.val = 1 ↔ g = 0 := by
  revert g
  decide

set_option maxRecDepth 2048 in
theorem cube_mul (d : ZMod 9) : (x ^ d.val * y) ^ (3 : ℕ) = 1 := by
  revert d
  decide

set_option maxRecDepth 2048 in
theorem x_pow_nine : x ^ (9 : ℕ) = 1 := by decide

set_option maxRecDepth 2048 in
theorem commutes_three (h : ZMod 9) (hh : ∃ k : ZMod 9, h = 3 * k) :
    y * x ^ h.val = x ^ h.val * y := by
  revert h
  decide


def inH (g : ZMod 9) : Prop := ∃ h : ZMod 9, g = 3 * h

instance (g : ZMod 9) : Decidable (inH g) :=
  inferInstanceAs (Decidable (∃ h : ZMod 9, g = 3 * h))

theorem inH_cases (g : ZMod 9) : inH g ↔ g = 0 ∨ g = 3 ∨ g = 6 := by
  revert g
  decide

theorem inH_dvd (g : ZMod 9) : inH g ↔ 3 ∣ g.val := by
  revert g
  decide

theorem kappa_on_H (κ : ZMod 9 ≃ ZMod 9)
    (hκ : ∀ h g, inH h → κ (h + g) = κ h + κ g) :
    κ 0 = 0 ∧ (κ 3 = 3 ∨ κ 3 = 6) ∧ (∀ h, inH h → inH (κ h)) ∧
      (κ 3 = 3 → ∀ h, inH h → κ h = h) := by
  have hz : κ 0 = 0 := by
    have hz := hκ 0 0 (by decide)
    simp only [zero_add] at hz
    exact add_left_cancel (show κ 0 + κ 0 = κ 0 + 0 by simpa using hz.symm)
  have h6 : κ 6 = κ 3 + κ 3 := hκ 3 3 (by decide)
  have ht : (0 : ZMod 9) = κ 3 + (κ 3 + κ 3) := by
    have h := hκ 3 6 (by decide)
    change κ 0 = κ 3 + κ 6 at h
    rwa [hz, h6] at h
  have hnz : κ 3 ≠ 0 := fun h => (by decide : (3 : ZMod 9) ≠ 0) (κ.injective (h.trans hz.symm))
  have order_check : ∀ z : ZMod 9, z ≠ 0 → 0 = z + (z + z) → z = 3 ∨ z = 6 := by decide
  have hc := order_check (κ 3) hnz ht
  refine ⟨hz, hc, ?_, ?_⟩
  · intro h hh
    rcases (inH_cases h).mp hh with rfl | rfl | rfl
    · rw [hz]
      decide
    · rcases hc with h3 | h3 <;> rw [h3] <;> decide
    · rcases hc with h3 | h3 <;> rw [h6, h3] <;> decide
  · intro h3 h hh
    rcases (inH_cases h).mp hh with rfl | rfl | rfl
    · exact hz
    · exact h3
    · rw [h6, h3]
      decide

def u : FreeGroup Bool := FreeGroup.of false

def v : FreeGroup Bool := FreeGroup.of true

def word (g : ZMod 9) : FreeGroup Bool := u ^ g.val

def relations (κ : ZMod 9 ≃ ZMod 9) : Set (FreeGroup Bool) :=
  { r | r = u ^ (9 : ℕ) ∨
    (∃ h : ZMod 9, inH h ∧ r = v * word h * v⁻¹ * (word (κ h))⁻¹) ∨
    (∃ t : Fin 3, r = (word ((t.val : ZMod 9) - κ (t.val : ZMod 9)) * v) ^ (3 : ℕ)) }

def evaluate {G : Type*} [Group G] (U V : G) : FreeGroup Bool →* G :=
  FreeGroup.lift (fun b => if b then V else U)

@[simp] theorem evaluate_u {G : Type*} [Group G] (U V : G) :
    evaluate U V u = U := by simp [evaluate, u]

@[simp] theorem evaluate_v {G : Type*} [Group G] (U V : G) :
    evaluate U V v = V := by simp [evaluate, v]

theorem evaluate_kills {G : Type*} [Group G] (U V : G) (κ : ZMod 9 ≃ ZMod 9)
    (hU : U ^ (9 : ℕ) = 1)
    (hH : ∀ h, inH h → V * U ^ h.val * V⁻¹ = U ^ (κ h).val)
    (hV : ∀ d : ZMod 9, (U ^ d.val * V) ^ (3 : ℕ) = 1) :
    Subgroup.normalClosure (relations κ) ≤ (evaluate U V).ker := by
  apply Subgroup.normalClosure_le_normal
  intro r hr
  apply MonoidHom.mem_ker.mpr
  rcases hr with rfl | ⟨h, hh, rfl⟩ | ⟨t, rfl⟩
  · simpa only [map_pow, evaluate_u] using hU
  · simp only [word, map_mul, map_inv, map_pow, evaluate_u, evaluate_v, hH h hh, mul_inv_cancel]
  · simpa only [word, map_pow, map_mul, evaluate_u, evaluate_v] using hV _

def shift : Equiv.Perm (ZMod 3) := Equiv.addRight 1

theorem shift_pow_H (g : ZMod 9) : shift ^ g.val = 1 ↔ inH g := by
  revert g
  decide

theorem shift_cube (d : ZMod 9) : (shift ^ d.val * 1) ^ (3 : ℕ) = 1 := by
  revert d
  decide

theorem shift_nine : shift ^ (9 : ℕ) = 1 := by decide

theorem collapse {G : Type*} [Group G] {Z V : G}
    (hZ : Z ^ (3 : ℕ) = 1) (hV : V ^ (3 : ℕ) = 1)
    (hc : V * Z * V⁻¹ = Z ^ (2 : ℕ)) : Z = 1 := by
  have square : V * Z ^ (2 : ℕ) * V⁻¹ = Z ^ (4 : ℕ) := calc
    _ = (V * Z * V⁻¹) ^ (2 : ℕ) := conj_pow.symm
    _ = _ := by rw [hc]; group
  have fourth : V * Z ^ (4 : ℕ) * V⁻¹ = Z ^ (8 : ℕ) := calc
    _ = (V * Z * V⁻¹) ^ (4 : ℕ) := conj_pow.symm
    _ = _ := by rw [hc]; group
  have he : Z * 1 = Z * Z := calc
    _ = V ^ (3 : ℕ) * Z * (V ^ (3 : ℕ))⁻¹ := by simp [hV]
    _ = V * (V * (V * Z * V⁻¹) * V⁻¹) * V⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul, mul_inv_rev]
      group
    _ = Z ^ (8 : ℕ) := by rw [hc, square, fourth]
    _ = (Z ^ (3 : ℕ)) ^ (2 : ℕ) * (Z * Z) := by group
    _ = _ := by simp [hZ]
  exact (mul_left_cancel he).symm


theorem kernel (κ : ZMod 9 ≃ ZMod 9)
    (hκ : ∀ h g, inH h → κ (h + g) = κ h + κ g)
    (g : ZMod 9) :
    u ^ g.val ∈ Subgroup.normalClosure (relations κ) ↔
      g = 0 ∨ (κ 3 = 6 ∧ inH g) := by
  obtain ⟨h0, h3 | h3, hH, hfix⟩ := kappa_on_H κ hκ
  · have kills := evaluate_kills x y κ x_pow_nine (fun h hh => by
      rw [hfix h3 h hh, commutes_three h hh, mul_assoc, mul_inv_cancel, mul_one]) cube_mul
    constructor
    · intro hg
      have he := MonoidHom.mem_ker.mp (kills hg)
      rw [map_pow, evaluate_u] at he
      exact Or.inl ((x_pow_eq_one g).mp he)
    · rintro (rfl | ⟨hc, _⟩)
      · simp
      · exact False.elim ((by decide : (3 : ZMod 9) ≠ 6) (h3.symm.trans hc))
  · have kills := evaluate_kills shift 1 κ shift_nine (fun h hh => by
      rw [(shift_pow_H h).2 hh, (shift_pow_H (κ h)).2 (hH h hh)]
      simp) shift_cube
    constructor
    · intro hg
      have he := MonoidHom.mem_ker.mp (kills hg)
      rw [map_pow, evaluate_u] at he
      exact Or.inr ⟨h3, (shift_pow_H g).mp he⟩
    · rintro (rfl | ⟨_, hg⟩)
      · simp
      · let Q := Subgroup.normalClosure (relations κ)
        let q : FreeGroup Bool →* FreeGroup Bool ⧸ Q := QuotientGroup.mk' Q
        let U := q u
        let V := q v
        have rel_eq {r : FreeGroup Bool} (hr : r ∈ relations κ) : q r = 1 :=
          (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure hr)
        have hU : U ^ (9 : ℕ) = 1 := by
          simpa only [U, map_pow] using rel_eq (Or.inl rfl : u ^ (9 : ℕ) ∈ relations κ)
        have hV : V ^ (3 : ℕ) = 1 := by
          have h := rel_eq (Or.inr (Or.inr ⟨0, rfl⟩) :
            (word (((0 : Fin 3).val : ZMod 9) - κ ((0 : Fin 3).val : ZMod 9)) * v) ^
              (3 : ℕ) ∈ relations κ)
          change q ((word (0 - κ 0) * v) ^ (3 : ℕ)) = 1 at h
          simpa [word, V, h0] using h
        have hconj : V * U ^ (3 : ℕ) * V⁻¹ = U ^ (6 : ℕ) := by
          have h := rel_eq (Or.inr (Or.inl ⟨3, by decide, rfl⟩) :
            v * word 3 * v⁻¹ * (word (κ 3))⁻¹ ∈ relations κ)
          rw [h3] at h
          have hv : (3 : ZMod 9).val = 3 := by decide
          have hw : (6 : ZMod 9).val = 6 := by decide
          simp only [word, hv, hw, map_mul, map_inv, map_pow] at h
          exact eq_of_mul_inv_eq_one h
        have hU3 : U ^ (3 : ℕ) = 1 :=
          collapse (by rw [← pow_mul]; exact hU) hV
            (by rw [← pow_mul]; exact hconj)
        obtain ⟨k, hk⟩ := (inH_dvd g).mp hg
        apply (QuotientGroup.eq_one_iff _).1
        change q (u ^ g.val) = 1
        rw [map_pow]
        change U ^ g.val = 1
        rw [hk, pow_mul, hU3, one_pow]

end PowerQuotient

theorem wishpool_solution : wishpool_target_prop := by
  intro κ
  dsimp only
  intro hκ _ _ g
  exact PowerQuotient.kernel κ hκ g
