import ProOneRecolour

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {B : Finset α}
variable {E : Finset β} {edge : β → Finset α} {i j : α} {x : β} {f : α → Fin 3} {c : Fin 3}

theorem cheap_colour (E : Finset β) (edge : β → Finset α)
    (n : ∀ t ∈ E, (edge t).card = 2) :
    ∃ f : α → Fin 3, 3 * (sameColour E edge f).card ≤ E.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases w : E.Nonempty
    · obtain ⟨t,z⟩ := w
      obtain ⟨i,u⟩ := card_pos.mp (show 0 < (edge t).card by rw [n t z];decide)
      let L := E.filter (fun a => i ∉ edge a)
      let R := E.filter (fun a => i ∈ edge a)
      have small : L ⊂ E :=
        ⟨filter_subset _ _,fun h => (mem_filter.mp (h z)).2 u⟩
      obtain ⟨f,old⟩ := ih L small (fun a k => n a (small.1 k))
      obtain ⟨c,now⟩ := cheap_paint (E := R) (i := i) (edge := edge) f
        (fun _ q => (mem_filter.mp q).2) (fun a k => n a (mem_filter.mp k).1)
      refine ⟨paint f i c,?_⟩
      have sub : sameColour E edge (paint f i c) ⊆
          sameColour L edge f ∪ sameColour R edge (paint f i c) := by
        intro a k
        obtain ⟨v,q⟩ := mem_same.mp k
        by_cases hit : i ∈ edge a
        · exact mem_union_right _ (mem_same.mpr ⟨mem_filter.mpr ⟨v,hit⟩,q⟩)
        exact mem_union_left _ (mem_same.mpr ⟨mem_filter.mpr ⟨v,hit⟩,paint.old hit q⟩)
      have b := (card_le_card sub).trans (card_union_le _ _)
      have p : R.card + L.card = E.card := card_filter_add_card_filter_not (s:=E) (fun a => i ∈ edge a)
      omega
    rw [not_nonempty_iff_eq_empty.mp w]
    refine ⟨fun _ => 0,?_⟩
    simp [sameColour]

theorem monochromatic_pair (f : α → Fin 3) (b : B.card = 4) :
    ∃ T ∈ powersetCard 2 B, Mono f T := by
  have p : ¬ Set.InjOn f ↑B := by
    intro h
    have e := card_image_of_injOn h
    have d := card_le_univ (B.image f)
    rw [e,b,Fintype.card_fin] at d
    omega
  unfold Set.InjOn at p
  push Not at p
  obtain ⟨x,hx,y,hy,eq,ne⟩ := p
  refine ⟨{x,y},mem_powersetCard.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair ne⟩,?_⟩
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  grind

end Sauer.Products.Main
