import MulTokens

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

structure Bounds (M F : Family α) : Prop where
  maximum : MaximalSize F M
  uniform : Uniform 4 F
  bound : Bounded F M

abbrev Full (M F : Family α) (w : Loom α) (K : Finset (Slot α)) :=
  Clique (slots M F) (Wire M F w) K

def stub (M F : Family α) (w : Loom α) (p q : Slot α) : Finset α := by
  classical
  exact if h : Wire M F w p q then Classical.choose h else ∅

theorem Wire.stub_tie (h : Wire M F w p q) :
    Tie M F w (stub M F w p q) p q := by
  classical
  simp only [stub, dif_pos h]
  exact Classical.choose_spec h

theorem Sound.inject (b : Sound M F w) (p : Slot α) :
    Set.InjOn (stub M F w p) (neighbors (slots M F) (Wire M F w) p) := by
  intro x i y j h
  have t := (mem_neighbors.mp i).2.stub_tie
  rw [h] at t
  exact t.only b (mem_neighbors.mp j).2.stub_tie

theorem Sound.alloc (b : Sound M F w) (p : Slot α) :
    (neighbors (slots M F) (Wire M F w) p).image (stub M F w p) ⊆ tokens M F p := by
  intro T h
  obtain ⟨q,g,rfl⟩ := mem_image.mp h
  exact (mem_neighbors.mp g).2.stub_tie.token b

theorem Sound.degree (b : Sound M F w) (a : Bounds M F) :
    Subcubic (slots M F) (Wire M F w) := by
  refine ⟨fun _ _ _ _ e => e.reverse b,?_,?_⟩
  · rintro p _ ⟨T,h⟩
    exact h.different b rfl
  · intro p h
    rw [← card_image_of_injOn (b.inject p)]
    exact (card_le_card (b.alloc p)).trans (tokens_size a.maximum a.uniform a.bound h)

theorem Full.filled (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) :
    (neighbors (slots M F) (Wire M F w) p).image (stub M F w p) = tokens M F p := by
  apply eq_of_subset_of_card_le (b.alloc p)
  rw [card_image_of_injOn (b.inject p),g.neighbors_exact (b.degree a) i,
    card_erase_of_mem i,g.2.1]
  exact tokens_size a.maximum a.uniform a.bound (g.1 i)

theorem Full.outlet (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) (h : T ∈ tokens M F p) :
    ∃ q ∈ K, Tie M F w T p q ∧ stub M F w p q = T := by
  rw [← g.filled b a i] at h
  obtain ⟨q,z,rfl⟩ := mem_image.mp h
  have t := mem_neighbors.mp z
  exact ⟨q,g.closed (b.degree a) i t.1 t.2,t.2.stub_tie,rfl⟩

theorem Full.no_double (g : Full M F w K) (b : Sound M F w) (a : Bounds M F)
    (i : p ∈ K) (j : Tie M F w T p q) (l : Tie M F w P p q) : T = P := by
  obtain ⟨v,_,x,y⟩ := g.outlet b a i (j.token b)
  obtain ⟨u,_,z,t⟩ := g.outlet b a i (l.token b)
  rw [x.only b j] at y
  rw [z.only b l] at t
  exact y.symm.trans t

end Sauer.FourUse
