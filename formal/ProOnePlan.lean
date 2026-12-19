import ProOneCollect
import ProOneToll
import ProOneCodes

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Products.Main
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {F M C L X Y : Family α} {s D J Z R : Finset ι} {G : ι → Family α}
variable {U V T P Q A B E H O W U' H' T' : Finset α}
variable {r b l g m n : ι}
variable {i j k v z a x y w t h u f p q d c o j' i' x' y' : α}

structure Plan (F M : Family α) (s : Finset ι) (G : ι → Family α)
    (D R Z : Finset ι) (f : ↥D → ι) : Prop where
  dom : ∀ r, r ∈ D ↔ SeparateD F M s G r
  ran : ∀ r, r ∈ R ↔ SeparateR F M s G r
  zones : Bags F M s G R Z
  inj : Function.Injective f
  assigned : ∀ i, Ask F M s G i.val (f i)

variable {f' : ↥D → ι}
theorem planning (F M : Family α) (s : Finset ι) (G : ι → Family α) :
    ∃ (D R Z : Finset ι) (f : ↥D → ι), Plan F M s G D R Z f := by
  classical
  let D := s.filter (SeparateD F M s G)
  let R := s.filter (SeparateR F M s G)
  have d : ∀ r ∈ D, SeparateD F M s G r := fun _ h => (mem_filter.mp h).2
  have b : ∀ r ∈ R, SeparateR F M s G r := fun _ h => (mem_filter.mp h).2
  obtain ⟨f,inj,v⟩ := choices_D d
  refine ⟨D,R,R.biUnion (requests F M s G),f,?_,?_,?_,inj,v⟩
  · intro r
    exact ⟨d r,fun k => mem_filter.mpr ⟨k.1.1.index,k⟩⟩
  · intro r
    exact ⟨b r,fun k => mem_filter.mpr ⟨k.1.1.index,k⟩⟩
  exact ⟨fun _ h => (b _ h).1.1,fun _ h => (b _ h).2,rfl⟩

theorem Plan.other (p : Plan F M s G D R Z f') (k : Due F M s G D f' r l) :
    l ∉ Z := by
  intro z
  obtain ⟨b,t,a⟩ := p.zones.live z
  have h := (p.ran b).mp t
  rcases k with v|⟨i,rfl,rfl⟩
  · obtain ⟨m,e,d⟩ := h.1.2 l a
    exact d ((v.2 b a).symm.trans (v.2 m e))
  exact separate_groups ((p.dom i.val).mp i.property) h (p.assigned i) a

theorem Plan.claim (p : Plan F M s G D R Z f')
    (a : Need F M s G r (row G r)) : r ∈ R ∨ ∃ l, Due F M s G D f' r l := by
  rcases a.either with h|⟨l,u⟩
  · by_cases d : SoloD F s G r
    · let i : ↥D := ⟨r,(p.dom r).mpr ⟨h,d⟩⟩
      exact .inr ⟨f' i,.inr ⟨i,rfl,rfl⟩⟩
    exact .inl ((p.ran r).mpr ⟨h,d⟩)
  exact .inr ⟨l,.inl u⟩

end Sauer.Products.Main
