import ProOneHall
import ProOneBills

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

def Unanimous (F M : Family α) (s : Finset ι) (G : ι → Family α) (r l : ι) : Prop :=
  Ask F M s G r l ∧ ∀ b, Ask F M s G b l → label G l r = label G l b

omit [DecidableEq ι] in
theorem Need.either (a : Need F M s G r (row G r)) :
    Pending F M s G r ∨ ∃ l, Unanimous F M s G r l := by
  by_cases k : Pending F M s G r
  · exact .inl k
  right
  unfold Pending at k
  simp only [a,true_and] at k
  push Not at k
  obtain ⟨l,u,v⟩ := k
  exact ⟨l,u,v⟩

def Due (F M : Family α) (s : Finset ι) (G : ι → Family α) (D : Finset ι)
    (f : ↥D → ι) (r l : ι) : Prop :=
  Unanimous F M s G r l ∨ ∃ i : ↥D, f i = l ∧ i.val = r

omit [DecidableEq ι] in
theorem Due.ask {f : ↥D → ι} (a : ∀ i, Ask F M s G i.val (f i))
    (p : Due F M s G D f r l) : Ask F M s G r l := by
  rcases p with h|⟨i,rfl,rfl⟩
  · exact h.1
  exact a i

omit [DecidableEq ι] in
theorem Due.unique {f : ↥D → ι} (a : ∀ i, Ask F M s G i.val (f i)) (inj : Function.Injective f)
    (p : Due F M s G D f r l) (q : Due F M s G D f b l) :
    label G l r = label G l b := by
  have v := p.ask a
  have w := q.ask a
  rcases p with h|⟨i,k,rfl⟩
  · exact h.2 b w
  rcases q with h|⟨j,u,rfl⟩
  · exact (h.2 i.val v).symm
  rw [inj (k.trans u.symm)]

theorem Scene.charge {f : ↥D → ι} (d : Scene F M s G) (a : ∀ i, Ask F M s G i.val (f i))
    (inj : Function.Injective f) (j : l ∈ s) (p : (G l).card = 2) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ Honour G C l ∧
      ∀ r, Due F M s G D f r l → Credit G C l r := by
  by_cases n : ∃ r, Due F M s G D f r l
  · obtain ⟨r,h⟩ := n
    obtain ⟨C,u,c,z,e⟩ := (h.ask a).purchase
    exact ⟨C,u,c,z,fun b k => e.exchange (h.unique a inj k)⟩
  obtain ⟨C,u,c,z⟩ := d.purchase j p
  exact ⟨C,u,c,z,fun r h => (n ⟨r,h⟩).elim⟩

end Sauer.Products.Main
