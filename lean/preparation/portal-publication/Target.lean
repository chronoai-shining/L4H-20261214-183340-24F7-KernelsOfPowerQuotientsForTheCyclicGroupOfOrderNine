import Mathlib

def wishpool_target_prop : Prop :=
  let u : FreeGroup Bool := FreeGroup.of false
  let y : FreeGroup Bool := FreeGroup.of true
  let word : ZMod 9 → FreeGroup Bool := fun g => u ^ g.val
  let inH : ZMod 9 → Prop := fun g => ∃ h : ZMod 9, g = 3 * h
  ∀ κ : ZMod 9 ≃ ZMod 9,
    let θ : ZMod 9 → ZMod 9 → ZMod 9 := fun a g => κ (a + g) - κ a
    (∀ h g : ZMod 9, inH h → κ (h + g) = κ h + κ g) →
    (∃ g : ZMod 9, ¬ inH (κ g - g)) →
    (∃ a g : ZMod 9, θ a (θ a (θ a g)) ≠ g) →
    let relators : Set (FreeGroup Bool) := { r |
      r = u ^ (9 : ℕ) ∨
        (∃ h : ZMod 9, inH h ∧ r = y * word h * y⁻¹ * (word (κ h))⁻¹) ∨
        (∃ t : Fin 3,
          r = (word ((t.val : ZMod 9) - κ (t.val : ZMod 9)) * y) ^ (3 : ℕ)) }
    ∀ g : ZMod 9,
      u ^ g.val ∈ Subgroup.normalClosure relators ↔
        g = 0 ∨ (κ 3 = 6 ∧ inH g)
