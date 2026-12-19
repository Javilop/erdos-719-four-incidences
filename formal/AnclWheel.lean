import AnclSecond

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}

/-- The nonlateral source. The directed cycle is recorded as a
permutation of the three support indices. -/
structure Wheel (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (step pigment : α → α) : Prop
    extends Source M F U B I e d tail wing where
  next : ∀ i ∈ I, step i ∈ I
  change : ∀ i ∈ I, step i ≠ i
  injective : Set.InjOn step I
  colour : ∀ i ∈ I, pigment i ∈ B
  form : ∀ i ∈ I, wing i = {pigment i,i,tail i,step i}

theorem Wheel.covers (q : Wheel M F U B I e d tail wing step pigment) :
    I.image step = I :=
  eq_of_subset_of_card_le (image_subset_iff.mpr q.next)
    (card_image_of_injOn q.injective).ge

theorem Wheel.force (q : Wheel M F U B I e d tail wing step pigment)
    (u : i ∈ I) (h4 : H.card = 4) (h : Touch H (wing i)) (n : ¬Touch H (bar B i (tail i))) :
    step i ∈ H ∧ (i ∈ H ∨ tail i ∈ H) := by
  constructor
  · by_contra v
    apply n
    have incl : (wing i).erase (step i) ⊆ bar B i (tail i) := by
      intro b t
      rw [q.form _ u] at t
      have := q.colour _ u
      simp only [mem_erase,mem_insert,mem_singleton] at t
      rw [mem_bar]
      grind
    have co : H \ bar B i (tail i) ⊆ H \ wing i := by
      intro a k
      obtain ⟨r,z⟩ := mem_sdiff.mp k
      exact mem_sdiff.mpr ⟨r,fun g => z (incl (mem_erase.mpr
        ⟨fun e => v (e ▸ r),g⟩))⟩
    have t : H.card = (bar B i (tail i)).card := by
      rw [h4,bar,card_insert_of_notMem
        (by simp [(q.foreign u).2.2,(q.foreign u).2.1]),
        card_insert_of_notMem (q.foreign u).1,q.two]
    have m := (card_le_card co).trans h.1
    exact ⟨m,by rw [← card_sdiff_comm t];exact m⟩
  by_contra! p
  have a : i ∈ wing i := by rw [q.form _ u];simp
  have b : tail i ∈ wing i := by rw [q.form _ u];simp
  exact (q.foreign u).2.2 (h.symm.unique b p.2 a p.1)

theorem Wheel.bridge (q : Wheel M F U B I e d tail wing step pigment)
    (z : Connector M F U W Z) (u : i ∈ I) : ¬Touch (wing i) Z := by
  intro t
  have a : i ∈ wing i := by rw [q.form _ u];simp
  have b : tail i ∈ wing i := by rw [q.form _ u];simp
  have c : step i ∈ wing i := by rw [q.form _ u];simp
  have d₀ := (q.foreign u).2.2
  have e₀ := q.change _ u
  have g : tail i ≠ step i := fun e => q.side _ u (e.symm ▸ q.next _ u)
  have short {x y : α} (v : x ∈ Z) (w : y ∈ Z) (p : x ∉ U) (r : y ∉ U) :
      x = y := z.left.2.symm.unique v p w r
  by_cases k : i ∈ Z
  · have l : tail i ∉ Z := fun j => d₀ (short j k (q.outer _ u) (q.index _ u))
    exact e₀ (short (t.keep b l c g.symm) k (q.index _ (q.next _ u)) (q.index _ u))
  exact g (short (t.keep a k b d₀) (t.keep a k c e₀) (q.outer _ u) (q.index _ (q.next _ u)))

end Sauer.Anchors
