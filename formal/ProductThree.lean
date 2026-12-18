import ProductUnique

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {x y i j w t j' t' : α} {H : Finset α}

/-- At a swap only three faces can meet another position. -/
theorem other_faces (u : U.card = 4) (hi : i ∈ U) (w0 : w ∉ U)
    (p : P.card = 4) (away : ¬ Touch U P) (o : Touch (swapOne U i w) P) :
    ∃ z ∈ U.erase i, (swapOne U i w).erase z ⊆ P := by
  have n : swapOne U i w ≠ P := by
    intro e
    exact away (e ▸ swap_hit u hi w0)
  obtain ⟨z,hz,nz⟩ := vanish ((swap_size u hi w0).trans p.symm) n
  exact ⟨z, (mem_insert.mp hz).resolve_left
    (fun e => nz (e.symm ▸ (omit_in u p hi w0 away o).2.1)),o.side hz nz⟩

omit [DecidableEq ι] in
/-- Distinct labels and tips with witnesses at disjoint positions
use distinct faces at a fixed incoming swap. -/
theorem three_contacts (u : U.card = 4) (hi : i ∈ U) (w0 : w ∉ U)
    {A : Finset ι} (D : ι → Finset α)
    (cards : ∀ a ∈ A, (D a).card = 4)
    (away : ∀ a ∈ A, ¬ Touch U (D a))
    (meets : ∀ a ∈ A, Touch (swapOne U i w) (D a))
    (sep : ∀ a ∈ A, ∀ b ∈ A, Touch (D a) (D b) → a = b) : A.card ≤ 3 := by
  have E : ∀ a : A, ∃ z ∈ U.erase i, (swapOne U i w).erase z ⊆ D a :=
    fun a => other_faces u hi w0 (cards a a.property) (away a a.property) (meets a a.property)
  choose f hf hsub using E
  let g : A → (U.erase i) := fun a => ⟨f a,hf a⟩
  have inj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply sep a a.property b b.property
    have e : f a = f b := congrArg Subtype.val hab
    refine touching_face ((cards a a.property).trans (cards b b.property).symm)
      ?_ (hsub a) (e.symm ▸ hsub b)
    have mem : f a ∈ swapOne U i w := mem_insert_of_mem (hf a)
    rw [card_erase_of_mem mem,swap_size u hi w0,cards a a.property]
  have z := Fintype.card_le_of_injective g inj
  simpa [card_erase_of_mem hi,u] using z

end Sauer.Products
