import ProOneCount

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {B : Finset α}
variable {E : Finset β} {edge : β → Finset α} {i j : α} {x : β} {f : α → Fin 3} {c : Fin 3}

def Mono (f : α → Fin 3) (B : Finset α) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, f i = f j

def paint (f : α → Fin 3) (i : α) (c : Fin 3) : α → Fin 3 :=
  fun j => if j = i then c else f j

def sameColour (E : Finset β) (edge : β → Finset α) (f : α → Fin 3) : Finset β := by
  classical
  exact E.filter (fun t => Mono f (edge t))

omit [DecidableEq α] [DecidableEq β] in
theorem mem_same : x ∈ sameColour E edge f ↔ x ∈ E ∧ Mono f (edge x) := by
  classical
  exact mem_filter

omit [DecidableEq β] in
theorem paint.old (h : i ∉ B) (a : Mono (paint f i c) B) : Mono f B := by
  intro x p y q
  have x' : x ≠ i := fun e => h (e ▸ p)
  have y' : y ≠ i := fun e => h (e ▸ q)
  simpa [paint,x',y'] using a x p y q

omit [DecidableEq β] in
theorem paint.unique (h : i ∈ B) (n : B.card = 2) {k : Fin 3}
    (a : Mono (paint f i c) B) (b : Mono (paint f i k) B) : c = k := by
  obtain ⟨j,jp⟩ := card_pos.mp (show 0 < (B.erase i).card by rw [card_erase_of_mem h,n];decide)
  obtain ⟨e,jB⟩ := mem_erase.mp jp
  have u := a i h j jB
  have v := b i h j jB
  simp [paint,e] at u v
  exact u.trans v.symm

omit [DecidableEq β] in
theorem cheap_paint (f : α → Fin 3) (h : ∀ t ∈ E, i ∈ edge t)
    (n : ∀ t ∈ E, (edge t).card = 2) :
    ∃ c : Fin 3, 3 * (sameColour E edge (paint f i c)).card ≤ E.card := by
  classical
  let R (c : Fin 3) (t : β) := Mono (paint f i c) (edge t)
  let A := univ (α := Fin 3)
  have one : ∀ t ∈ E, (A.bipartiteBelow R t).card ≤ 1 := by
    intro t u
    apply card_le_one.mpr
    intro c v k w
    rw [mem_bipartiteBelow] at v w
    exact paint.unique (h t u) (n t u) v.2 w.2
  by_contra! p
  have many : ∀ c ∈ A, E.card + 1 ≤ 3 * (E.bipartiteAbove R c).card := by
    intro c _
    have a : E.bipartiteAbove R c = sameColour E edge (paint f i c) := by
      ext t
      rw [mem_bipartiteAbove,mem_same]
    rw [a]
    exact p c
  have s : ∑ _ ∈ A, (E.card + 1) ≤ ∑ c ∈ A, 3 * (E.bipartiteAbove R c).card :=
    sum_le_sum many
  rw [← mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R] at s
  have z : ∑ t ∈ E, (A.bipartiteBelow R t).card ≤ ∑ _ ∈ E, 1 := sum_le_sum one
  have := s.trans (Nat.mul_le_mul_left 3 z)
  simp [A] at this

end Sauer.Products.Main
