import ProOneKey

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

/-- For a fixed witness, no other group can have both its ends
    touched by the two substitutions at these directions. -/
theorem Witness.free_end (a : Witness F M s G r U l i j x y H)
    (d : g ∈ s) (n : g ≠ r) (e : g ≠ l) :
    ∃ P ∈ G g, ¬Touch (swapOne U i x) P ∧ ¬Touch (swapOne U j y) P := by
  obtain ⟨P,p,c⟩ := (mem_tips.mp a.left).2.2 g d n
  by_cases z : Touch (swapOne U j y) P
  · obtain ⟨Q,q,f⟩ := (mem_tips.mp a.right).2.2 g d n
    refine ⟨Q,q,fun t => ?_,f⟩
    obtain ⟨_,_,_,_,u,_⟩ := a.toNeed.saturated a.first a.left d n q t
    obtain ⟨_,_,_,_,v,_⟩ := a.toNeed.saturated a.last a.right d n p z
    exact e (a.transverse u v).symm
  exact ⟨P,p,c,z⟩

/- All four possible contacts have the same two choices for a tip.
    The two options of any blocking group must realise both choices. -/
omit [DecidableEq ι] in
theorem Gate.pinned (a : Gate G l H x y)
    (f : ∀ P ∈ G l, P = insert w (plate G l) ∨ P = insert t (plate G l)) :
    pegs G l = {w,t} := by
  have p := f _ a.left
  have q := f _ a.flip.left
  rw [a.core] at p q
  have inj (i j) (v : i ∉ H) (h : insert i H = insert j H) : i = j :=
    (mem_insert.mp (h ▸ mem_insert_self _ _ : i ∈ insert j H)).resolve_right v
  have e := p.imp (inj _ _ a.xout) (inj _ _ a.xout)
  have z := q.imp (inj _ _ a.yout) (inj _ _ a.yout)
  rw [a.points]
  ext i
  have := a.xy
  simp only [mem_insert,mem_singleton]
  grind

/-- If a group is forced by the four substitutions then one of
    its contacts involves the distinct-tip single. -/
theorem Witness.cannot (a : Witness F M s G r U l i j x y H)
    (b : Witness F M s G m V l v k x y H)
    (d : Distinct F s G r U) (t : g ∈ s) (gr : g ≠ r) (gm : g ≠ m) (gl : g ≠ l)
    (f : ∀ P ∈ G g, Touch (swapOne U i x) P ∨ Touch (swapOne U j y) P ∨
      Touch (swapOne V v x) P ∨ Touch (swapOne V k y) P) : False := by
  have head : ∀ P ∈ G g, P = insert x (plate G g) ∨ P = insert y (plate G g) := by
    intro P p
    rcases f _ p with h|h|h|h
    · obtain ⟨_,_,_,_,q,v⟩ := a.toNeed.saturated a.first a.left t gr p h
      exact .inl (by rw [q.gate.core,v])
    · obtain ⟨_,_,_,_,q,v⟩ := a.toNeed.saturated a.last a.right t gr p h
      exact .inr (by rw [q.gate.core,v])
    · obtain ⟨_,_,_,_,q,v⟩ := b.toNeed.saturated b.first b.left t gm p h
      exact .inl (by rw [q.gate.core,v])
    obtain ⟨_,_,_,_,q,v⟩ := b.toNeed.saturated b.last b.right t gm p h
    exact .inr (by rw [q.gate.core,v])
  obtain ⟨P,p,z,w⟩ := b.free_end t gm gl
  rcases f _ p with h|h|h|h
  · obtain ⟨_,_,_,_,q,_⟩ := a.toNeed.saturated a.first a.left t gr p h
    exact gl (a.distinguish d q (a.gate.points.trans (q.gate.pinned head).symm)).symm
  · obtain ⟨_,_,_,_,q,_⟩ := a.toNeed.saturated a.last a.right t gr p h
    exact gl (a.distinguish d q (a.gate.points.trans (q.gate.pinned head).symm)).symm
  · exact z h
  exact w h

end Sauer.Products.Main
