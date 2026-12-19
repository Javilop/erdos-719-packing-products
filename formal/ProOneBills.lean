import ProOneSix

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def Honour (G : ι → Family α) (C : Family α) (l : ι) : Prop :=
  ∀ T, (∀ W ∈ G l, Touch T W) → Paid C T

def Credit (G : ι → Family α) (C : Family α) (l r : ι) : Prop :=
  ∃ x ∈ pegs G l, insert x (label G l r) ∈ C

def Assisted (F M : Family α) (s : Finset ι) (G : ι → Family α) (C : Family α) (r : ι) : Prop :=
  ∃ l, Ask F M s G r l ∧ Credit G C l r

omit [DecidableEq ι] in
theorem Honour.mono (a : Honour G C l) (v : C ⊆ L) : Honour G L l :=
  fun T p => (a T p).mono v

omit [DecidableEq ι] in
theorem Credit.mono (a : Credit G C l r) (v : C ⊆ L) : Credit G L l r := by
  obtain ⟨x,p,q⟩ := a
  exact ⟨x,p,v q⟩

omit [DecidableEq ι] in
theorem Assisted.mono (a : Assisted F M s G C r) (v : C ⊆ L) :
    Assisted F M s G L r := by
  obtain ⟨l,d,f⟩ := a
  exact ⟨l,d,f.mono v⟩

omit [DecidableEq ι] in
theorem Credit.exchange (a : Credit G C l r) (h : label G l r = label G l b) :
    Credit G C l b := by rw [Credit,← h];exact a

omit [DecidableEq ι] in
theorem Ask.purchase (d : Ask F M s G r l) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ Honour G C l ∧ Credit G C l r := by
  have b := d.size
  obtain ⟨i,j,x,y,H,a⟩ := d
  have p : label G l r ⊆ H := by rw [label,tag,a.gate.core];exact inter_subset_left
  obtain ⟨C,u,c,_,z,pay⟩ := prescribe a.triple a.xout a.yout a.xy p b
  refine ⟨C,u,c,?_,x,by rw [a.gate.points];simp,z⟩
  intro T ok
  exact pay T (ok _ a.gate.left) (ok _ a.gate.flip.left)

theorem Scene.purchase (d : Scene F M s G) (v : l ∈ s) (p : (G l).card = 2) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ Honour G C l := by
  obtain ⟨P,h,Q,k,n⟩ := one_lt_card.mp (show 1 < (G l).card by rw [p];decide)
  obtain ⟨C,u,c,pay⟩ := ends_payment (d.size4 _ (d.valid l v h)) (d.size4 _ (d.valid l v k))
      n (d.one_position h k v)
  exact ⟨C,u,c,fun T f => pay T (f _ h) (f _ k)⟩

omit [DecidableEq ι] in
theorem pegs_away (k : x ∈ pegs G l) : x ∉ plate G l := (mem_sdiff.mp k).2

omit [DecidableEq ι] in
theorem Ask.bilateral (d : Ask F M s G r l)
    (h : plate G l ∈ C) (k : ∀ i ∈ label G l r, insert i (pegs G l) ∈ C) :
    Honour G C l := by
  obtain ⟨w,t,ne,b⟩ := card_eq_two.mp d.size
  obtain ⟨i,j,x,y,H,a⟩ := d
  rw [b,a.gate.points] at k
  rw [a.gate.core] at h
  have f : ({w,t} : Finset α) ⊆ H := by
    rw [← b,label,tag,a.gate.core]
    exact inter_subset_left
  intro T p
  by_cases u : H ⊆ T
  · exact ⟨_,h,u⟩
  obtain ⟨v,hv,vt⟩ := Finset.not_subset.mp u
  have r1 (x' : α) (m : x' ∈ insert x H) (q : x' ≠ v) : x' ∈ T :=
    (p _ a.gate.left).symm.keep (mem_insert_of_mem hv) vt m q
  have xt : x ∈ T := r1 _ (mem_insert_self ..) (fun e => a.xout (e ▸ hv))
  have yt : y ∈ T := (p _ a.gate.flip.left).symm.keep
    (mem_insert_of_mem hv) vt (mem_insert_self ..) (fun e => a.yout (e ▸ hv))
  have g : ({x,y} : Finset α) ⊆ T := insert_subset xt (singleton_subset_iff.mpr yt)
  by_cases o : w = v
  · exact ⟨_,k t (by simp),insert_subset
      (r1 _ (mem_insert_of_mem (f (by simp : t ∈ ({w,t} : Finset α)))) (by grind)) g⟩
  exact ⟨_,k w (by simp),insert_subset (r1 _ (mem_insert_of_mem (f (mem_insert_self ..))) o) g⟩

end Sauer.Products.Main
