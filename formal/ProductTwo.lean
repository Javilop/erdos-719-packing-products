import ProductCombine

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {r b : ι} {i j : α} {D E : Finset ι}

theorem Choices.one_single (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (only : ∀ l ∈ s, l ≠ r → 1 < (G l).card) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * M.card ∧ Covers F L := by
  classical
  have u := sz U (h.valid r rs (by rw [one];simp))
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨D,X,a⟩ := h.prescription sz two rs one hi hj ne
  refine h.complete sz (insert_subset rs a.inside) a.uniform ?_ ?_ ?_
  · rw [card_insert_of_notMem (a.no_single one)]
    exact a.cost
  · intro l hl z
    exact only l hl (fun e => z (by simp [e]))
  · intro T t k
    by_cases q : Local s G r T
    · obtain ⟨l,hl,z⟩ := h.hit t
      have e : l = r := by
        by_contra x
        obtain ⟨R,hr,p⟩ := q l hl x
        exact p (z R hr)
      subst l
      exact a.locals T t q (z U (by rw [one];simp)).symm
    unfold Local at q
    push Not at q
    obtain ⟨l,hl,ne',z⟩ := q
    exact a.pairs _ ((mem_insert.mp (k l hl z)).resolve_left ne') T z

/-- Two single rows. Every shared contact is settled at the first,
and the second can avoid every paired position used at the first. -/
theorem Choices.two_singles (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (rs : r ∈ s) (one : G r = {U})
    (bs : b ∈ s) (one' : G b = {V}) (rb : r ≠ b)
    (only : ∀ l ∈ s, l ≠ r → l ≠ b → 1 < (G l).card) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * M.card ∧ Covers F L := by
  classical
  have ur : U ∈ G r := by rw [one];simp
  have vb : V ∈ G b := by rw [one'];simp
  have u := sz U (h.valid r rs ur)
  have v := sz V (h.valid b bs vb)
  obtain ⟨i,hi,j,hj,ne,sub⟩ := shared_pair u v (h.separate _ rs _ bs rb _ ur _ vb)
  obtain ⟨D,X,a⟩ := h.prescription sz two rs one hi hj ne
  obtain ⟨i',hi',j',hj',ne',avoid⟩ := free_pair v G (a.small.trans (show 3 ≤ 5 by decide))
  obtain ⟨E,Y,c⟩ := h.prescription sz two bs one' hi' hj' ne'
  have sep : Disjoint D E := disjoint_left.mpr fun l ld le =>
    avoid l ld (c.helpers l le).2
  have r0 : r ∉ D ∪ E := fun m =>
    (mem_union.mp m).elim (a.no_single one) (c.no_single one)
  have b0 : b ∉ insert r (D ∪ E) := fun m =>
    (mem_insert.mp m).elim rb.symm fun z =>
      (mem_union.mp z).elim (a.no_single one') (c.no_single one')
  refine h.complete sz (insert_subset bs (insert_subset rs (union_subset a.inside c.inside)))
    (union_uniform a.uniform c.uniform) ?_ ?_ ?_
  · rw [card_insert_of_notMem b0,card_insert_of_notMem r0,card_union_of_disjoint sep]
    have x := a.cost
    have y := c.cost
    have := card_union_le X Y
    omega
  · intro l hl z
    exact only l hl (fun e => z (by simp [e])) (fun e => z (by simp [e]))
  · intro T t k
    by_cases z : ∃ l ∈ D ∪ E, ∀ W ∈ G l, Touch T W
    · obtain ⟨l,hl,p⟩ := z
      rcases mem_union.mp hl with ld | le
      · exact (a.pairs l ld T p).mono subset_union_left
      · exact (c.pairs l le T p).mono subset_union_right
    have out (l) (hl : l ∈ s) (p : ∀ W ∈ G l, Touch T W) : l = b ∨ l = r := by
      rcases mem_insert.mp (k l hl p) with e|e
      · exact Or.inl e
      exact Or.inr ((mem_insert.mp e).resolve_right (fun m => z ⟨l,m,p⟩))
    by_cases tu : Touch T U
    · by_cases tv : Touch T V
      · exact (FirstTwo.shared u v hi hj ne sub tu.symm tv.symm
          (sz T t)).mono (a.initial.trans subset_union_left)
      refine (a.locals T t ?_ tu.symm).mono subset_union_left
      intro l hl lr
      by_contra! p
      have r' := (out l hl p).resolve_right lr
      subst l
      exact tv (p V vb)
    · obtain ⟨l,hl,p⟩ := h.hit t
      have q := (out l hl p).resolve_right (by intro m;subst l;exact tu (p U ur))
      subst l
      refine (c.locals T t ?_ (p V vb).symm).mono subset_union_right
      intro l hl lb
      by_contra! p'
      have n := (out l hl p').resolve_left lb
      subst l
      exact tu (p' U ur)

/-- Theorem 2 of the paper. All positions are nonempty and have at most
two rows. At most two positions have only one row. -/
theorem Choices.atMostTwo (h : Choices F M s G) (sz : Uniform 4 F)
    (two : ∀ l ∈ s, (G l).card ≤ 2)
    (sing : (s.filter fun l => (G l).card = 1).card ≤ 2) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * M.card ∧ Covers F L := by
  classical
  by_cases p : ∀ l ∈ s, 1 < (G l).card
  · exact h.allPairs sz p
  push Not at p
  obtain ⟨r,rs,z⟩ := p
  have q : (G r).card = 1 := z.antisymm (card_pos.mpr (h.nonempty r rs))
  obtain ⟨U,u⟩ := card_eq_one.mp q
  by_cases a : ∀ l ∈ s, l ≠ r → 1 < (G l).card
  · exact h.one_single sz two rs u a
  push Not at a
  obtain ⟨b,bs,br,b1⟩ := a
  have v : (G b).card = 1 := b1.antisymm (card_pos.mpr (h.nonempty b bs))
  obtain ⟨V,vb⟩ := card_eq_one.mp v
  refine h.two_singles sz two rs u bs vb br.symm ?_
  intro l hl lr lb
  by_contra! z
  have one : (G l).card = 1 := z.antisymm (card_pos.mpr (h.nonempty l hl))
  have sub : ({l,b,r} : Finset ι) ⊆ s.filter (fun j => (G j).card = 1) :=
    insert_subset (mem_filter.mpr ⟨hl,one⟩) (insert_subset (mem_filter.mpr ⟨bs,v⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨rs,q⟩)))
  have count := (card_le_card sub).trans sing
  simp [lr,lb,br] at count

end Sauer.Products
