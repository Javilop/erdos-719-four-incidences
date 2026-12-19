import AnclTaperArrow

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {J : Finset α} {k l z' : α} {r : α → β} {wing : α → Finset α} {gap peak : α → α}
/-- The formal passage from a single live ordinary component with
three marked positions to the two shapes of Section 7. -/
theorem Taper.scene (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ S, Scene M F (row w) B J (i w) (j w) (j ∘ r) wing S := by
  by_cases f : ∃ a ∈ J, gap a = a
  · obtain ⟨a,u,g⟩ := f
    exact ⟨insert (peak a) B,q.source m sz,fun _ l _ p => q.unique m sz l p,
      .inl ⟨peak a,q.lat m sz u g,rfl⟩⟩
  push Not at f
  let : Nonempty α := ⟨i w⟩
  have formula (a) (u : a ∈ J) := (q.arrow m sz u (f _ u)).2.2
  choose! pigment hp using formula
  have inj : Set.InjOn peak J := by
    intro a u b v y
    by_contra n
    obtain ⟨k,z,l,h⟩ := third_index q.three u v n
    rcases q.law m sz u v z n h l.symm with ⟨g,_⟩|⟨_,_,_,⟨p,t,_⟩|⟨p,t,_⟩⟩
    · exact f a u g
    · exact h (p.symm.trans (y.trans t))
    exact l (t.symm.trans (y.symm.trans p))
  exact ⟨∅,q.source m sz,fun _ l _ p => q.unique m sz l p,
    .inr ⟨peak,pigment,⟨q.source m sz,fun _ l => (q.arrow m sz l (f _ l)).1,
      fun _ l => (q.arrow m sz l (f _ l)).2.1,inj,fun _ u => (hp _ u).1,
      fun _ u => (hp _ u).2⟩,rfl⟩⟩

end Sauer.Anchors
