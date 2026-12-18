import ProductOrder

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M X Y C : Family α} {U V T P Q : Finset α} {s : Finset ι}

variable {G : ι → Family α} {r b : ι} {i j : α} {D E : Finset ι}

omit [DecidableEq ι] in
lemma free_pair (u : U.card = 4) (G : ι → Family α) (c : D.card ≤ 5) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∀ l ∈ D, ({i,j} : Finset α) ∉ blockKeys U (G l) := by
  let B := D.biUnion fun l => blockKeys U (G l)
  have a : B.card ≤ D.card := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1)
      fun l _ => blockKeys_size).trans ?_)
    simp
  have n : ¬ U.powersetCard 2 ⊆ B := by
    intro k
    have d := card_le_card k
    rw [card_powersetCard,u,show Nat.choose 4 2 = 6 by decide] at d
    omega
  obtain ⟨A,ha,out⟩ := Finset.not_subset.mp n
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
  exact ⟨i,sub (mem_insert_self ..), j, sub (by simp), ne,
    fun l hl h => out (mem_biUnion.mpr ⟨l,hl,h⟩)⟩

omit [DecidableEq ι] in
lemma shared_pair (u : U.card = 4) (v : V.card = 4) (no : ¬ Touch U V) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ U ∩ V ⊆ ({i,j} : Finset α) := by
  have z : (U ∩ V).card ≤ 2 := by
    by_contra! h
    obtain ⟨A,a,m⟩ := exists_subset_card_eq (show 3 ≤ (U ∩ V).card by omega)
    exact no (touching_face (u.trans v.symm) (show A.card + 1 = U.card by omega)
      (a.trans inter_subset_left) (a.trans inter_subset_right))
  obtain ⟨A,a,b,c⟩ := exists_subsuperset_card_eq inter_subset_left z (by omega)
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp c
  exact ⟨i,b (mem_insert_self ..), j, b (by simp), ne, a⟩

omit [DecidableEq ι] in
lemma union_uniform {n : ℕ} (a : Uniform n X) (b : Uniform n Y) : Uniform n (X ∪ Y) := by
  intro T t
  exact (mem_union.mp t).elim (a T) (b T)

theorem Choices.complete (h : Choices F M s G) (sz : Uniform 4 F)
    (incl : D ⊆ s) (un : Uniform 3 C) (cost : C.card ≤ 3 * D.card)
    (other : ∀ l ∈ s, l ∉ D → 1 < (G l).card)
    (inside : ∀ T ∈ F, (∀ l ∈ s, (∀ W ∈ G l, Touch T W) → l ∈ D) → Paid C T) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * M.card ∧ Covers F L := by
  classical
  have ex (l : ι) : ∃ L : Family α, l ∈ s \ D → Uniform 3 L ∧ L.card ≤ 3 ∧
      ∀ T : Finset α, (∀ W ∈ G l, Touch T W) → Paid L T := by
    by_cases z : l ∈ s \ D
    · obtain ⟨ls,ld⟩ := mem_sdiff.mp z
      obtain ⟨P,p,Q,q,ne⟩ := one_lt_card.mp (other l ls ld)
      obtain ⟨L,u,c,pay⟩ := ends_payment (sz _ (h.valid l ls p)) (sz _ (h.valid l ls q))
        ne (h.one_position p q ls)
      exact ⟨L,fun _ => ⟨u,c,fun T k => pay T (k P p) (k Q q)⟩⟩
    exact ⟨∅,fun x => (z x).elim⟩
  choose L g using ex
  refine ⟨C ∪ (s \ D).biUnion L,union_uniform un ?_,?_,?_⟩
  · intro R hr
    obtain ⟨l,hl,m⟩ := mem_biUnion.mp hr
    exact (g l hl).1 R m
  · have c : ((s \ D).biUnion L).card ≤ (s \ D).card * 3 := by
      exact card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3)
        (fun l hl => (g l hl).2.1)).trans (by simp))
    have z := card_union_le C ((s \ D).biUnion L)
    have k := card_sdiff_add_card_eq_card incl
    rw [h.size]
    omega
  · intro T t
    by_cases q : ∀ l ∈ s, (∀ W ∈ G l, Touch T W) → l ∈ D
    · exact (inside T t q).mono subset_union_left
    push Not at q
    obtain ⟨l,ls,w,out⟩ := q
    have d := mem_sdiff.mpr ⟨ls,out⟩
    obtain ⟨A,a,z⟩ := (g l d).2.2 T w
    exact ⟨A,mem_union_right _ (mem_biUnion.mpr ⟨l,d,a⟩),z⟩

omit [DecidableEq ι] in
lemma Order.no_single (o : Order F s G r U i j D X) (one : G b = {V}) : b ∉ D := by
  intro m
  have := (o.helpers b m).1
  simp [one] at this

end Sauer.Products
