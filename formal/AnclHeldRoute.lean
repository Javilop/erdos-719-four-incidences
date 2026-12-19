import AnclRoutes

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
theorem Board.two_held (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : u ∈ L) (t : Thin M F slots row target u)
    (a : x ∈ slots u) (b : y ∈ slots u) (n : x ≠ y)
    (r : v ∈ reserves M F L slots row common target) (e : row x = row (chosen v))
    (s : t₀ ∈ reserves M F L slots row common target) (f : row y = row (chosen t₀)) :
    Route M F slots row face links chosen common (reserves M F L slots row common target) u := by
  obtain ⟨q,g⟩ := p.thin l t
  have neq : v ≠ t₀ := by
    rintro rfl
    exact n (q.distinct a b (e.trans f.symm))
  have j := g _ a _ b n
  obtain ⟨h,_,c⟩ := mem_reserves.mp r
  have k := (mem_reserves.mp s).1
  have paid := (p.at_hold r e).bridge (p.at_hold s f) m sz (p.live _ h _ k neq)
    (fun z => c z _ k neq) (p.distinct _ h _ k neq) (q.link _ a _ b n)
    (fun _ z => p.live _ h _ l (p.distinguish l t r).symm _ z _ j)
    (fun _ z => p.live _ k _ l (p.distinguish l t s).symm _ z _ j)
  rcases paid with i|i
  · exact .inr (.inl ⟨v,r,x,y,a,b,n,i⟩)
  exact .inr (.inl ⟨t₀,s,x,y,a,b,n,i⟩)

theorem Board.one_held (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : u ∈ L) (t : Thin M F slots row target u)
    (a : w ∈ slots u) (r : v ∈ reserves M F L slots row common target) (e : row w = row (chosen v))
    (b : x ∈ spotted M F row (slots u)) (c : y ∈ spotted M F row (slots u)) (n : x ≠ y) :
    Route M F slots row face links chosen common (reserves M F L slots row common target) u := by
  obtain ⟨q,g⟩ := p.thin l t
  have h := p.at_hold r e
  have neq {z} (k : z ∈ spotted M F row (slots u)) : w ≠ z := by
    have d := (mem_spotted.mp k).2
    rintro rfl
    rw [h.empty m sz] at d
    exact not_nonempty_empty d
  have paid := q.one_reservation m sz a n (neq b) (neq c) h
    (p.live _ (mem_reserves.mp r).1 _ l (p.distinguish l t r).symm) g b c
  rcases paid with i|i|⟨i,_⟩
  · exact .inr (.inl ⟨v,r,w,x,a,(mem_spotted.mp b).1,neq b,i⟩)
  · exact .inr (.inl ⟨v,r,w,y,a,(mem_spotted.mp c).1,neq c,i⟩)
  rw [e] at i
  exact .inr (.inr ⟨v,r,x,y,b,c,n,i⟩)

end Sauer.Anchors
