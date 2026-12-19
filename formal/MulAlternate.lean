import MulLit
import MulOrder
import AnclClean

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}
variable {w : Loom α}
open Sauer.Anchors
variable {K J : Finset (Slot α)}


variable {ρ : Finset α → Finset α → Prop} {x₁ x₂ y₁ y₂ : Slot α}

theorem Full.alternate (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) (j : q ∈ K)
    (e : Trail w V T P p q) (e' : Weave (page M F w.s V) (send w.s) ρ)
    (edges : ∀ X Y, ρ X Y → cross x₁ y₁ x₂ y₂ (send w.s X) (send w.s Y))
    (loss : ¬cross x₁ y₁ x₂ y₂ p q) (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ K)
    (sep : y₁ = y₂ → x₁ = x₂) : False := by
  obtain ⟨hw,_,ne⟩ := trail_page b e
  have lost : ¬Wire M F (replaceRoute w V ρ) p q := by
    rintro ⟨X,h⟩
    rcases after_route b h with ⟨old,diff⟩|⟨Y,f,hp,hq⟩
    · have eq := g.no_double b a i old (.inr (.inr ⟨V,P,e⟩))
      exact diff (eq.symm ▸ hw)
    exact loss (by rw [hp,hq]; exact edges X Y f)
  have add : NewEdges M F w (replaceRoute w V ρ) x₁ y₁ x₂ y₂ := by
    rintro r t ⟨X,h⟩
    rcases after_route b h with ⟨old,_⟩|⟨Y,f,hp,hq⟩
    · exact .inl ⟨X,old⟩
    exact .inr (by rw [hp,hq]; exact edges X Y f)
  exact z.swap g b a (b.new_route e') i j ne lost add h₁ h₂ sep

theorem duo_image {ι β : Type*} (f : ι → β) {a b x y : ι} (h : duo a b x y) :
    duo (f a) (f b) (f x) (f y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem Full.no_three (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) (j : q ∈ K)
    (e : Trail w V T P p q) (f : TriplePlan (page M F w.s V) (w.r V) T P Q) :
    False := by
  obtain ⟨ht,hp,ne⟩ := trail_page b e
  obtain ⟨eq,tp,tq,pq,plan⟩ := f
  have outside : send w.s Q ∉ K := by
    intro k
    obtain ⟨L,h,_⟩ := g.paired b a k (V := V) (by rw [eq];simp)
    rw [plan] at h
    rcases h with ⟨x,_⟩|⟨x,_⟩
    · exact tq x.symm
    exact pq x.symm
  obtain ⟨pair,rfl,rfl⟩ := e
  have r : Weave (page M F w.s V) (send w.s) (duo T Q) :=
    .three T Q P (by rw [eq];ext;simp [or_comm]) tq tp pq.symm
      (fun h => outside (h ▸ i))
  refine g.alternate z b a i j (V := V) (T := T) (P := P) ⟨pair,rfl,rfl⟩ r
    (x₁ := send w.s T) (x₂ := send w.s T)
    (y₁ := send w.s Q) (y₂ := send w.s Q)
    (fun _ _ h => .inl (duo_image _ h)) ?_ i i (fun _ => rfl)
  rintro (h|h) <;> rcases h with ⟨_,v⟩|⟨_,v⟩
  · exact outside (v ▸ j)
  · exact ne v.symm
  · exact outside (v ▸ j)
  exact ne v.symm

end Sauer.FourUse
