import MulAlternate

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


theorem Full.quad (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) (j : q ∈ K)
    (e : Trail w V T P p q) :
    ∃ Q A, QuadPlan (page M F w.s V) (w.r V) T P Q A := by
  rcases (b.routes V).order e.1 with ⟨Q,h⟩|h
  · exact (g.no_three z b a i j e h).elim
  exact h

theorem Full.pattern (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) (j : q ∈ K)
    (e : Trail w V T P p q) : Repeated M F w V p ∨ Repeated M F w V q := by
  obtain ⟨Q,A,eq,tp,tq,ta,pq,pa,qa,plan⟩ := g.quad z b a i j e
  have r : w.r V Q A := by rw [plan]; exact .inr (.inl ⟨rfl,rfl⟩)
  have f := b.routes V
  have n := f.different r
  have hq := f.left r
  have ha := f.left (f.flip r)
  obtain ⟨ht,hp,ne⟩ := trail_page b e
  obtain ⟨pair,rfl,rfl⟩ := e
  by_contra! h
  have tq' : send w.s T ≠ send w.s Q :=
    fun d => h.1 ⟨T,ht,Q,hq,tq,rfl,d.symm⟩
  have ta' : send w.s T ≠ send w.s A :=
    fun d => h.1 ⟨T,ht,A,ha,ta,rfl,d.symm⟩
  have pq' : send w.s P ≠ send w.s Q :=
    fun d => h.2 ⟨P,hp,Q,hq,pq,rfl,d.symm⟩
  have pa' : send w.s P ≠ send w.s A :=
    fun d => h.2 ⟨P,hp,A,ha,pa,rfl,d.symm⟩
  have r' : Weave (page M F w.s V) (send w.s) (cross T Q P A) :=
    .four T Q P A (by rw [eq];ext;simp [or_left_comm]) tq tp ta pq.symm qa pa tq' pa'
  refine g.alternate z b a i j (V := V) (T := T) (P := P) ⟨pair,rfl,rfl⟩ r'
    (x₁ := send w.s T) (x₂ := send w.s P)
    (y₁ := send w.s Q) (y₂ := send w.s A)
    (fun _ _ d => Or.imp (duo_image _) (duo_image _) d)
    ?_ i j (fun d => (n d).elim)
  rintro ((⟨_,v⟩|⟨u,_⟩)|(⟨u,_⟩|⟨u,_⟩))
  · exact pq' v
  · exact tq' u
  · exact ne u
  exact ta' u

end Sauer.FourUse
