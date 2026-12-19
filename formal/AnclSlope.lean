import AnclHits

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

/-- Three or more lateral private replacements share the face B+x. -/
structure Slope (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (x : α) : Prop
    extends Source M F U B I e d tail wing where
  out : x ∉ U
  missingIndex : x ∉ I
  no_tail : ∀ i ∈ I, x ≠ tail i
  formula : ∀ i ∈ I, wing i = bar B x (tail i)

theorem Slope.off (q : Slope M F U B I e d tail wing x) : x ∉ B :=
  fun i => q.out (q.toSource.core i)

theorem Slope.on_support (q : Slope M F U B I e d tail wing x) (u : i ∈ I) :
    Owner (bar B i (tail i)) (wing i) i x := by
  refine ⟨mem_bar.mpr (.inr (.inl rfl)),?_,?_⟩
  · intro l
    exact (mem_bar.mp l).elim (q.no_tail _ u) (fun v =>
      v.elim (fun a => q.missingIndex (a.symm ▸ u)) q.off)
  rw [q.formula _ u,bar_symm B i (tail i),bar_symm B x (tail i),bar,bar,
    erase_insert (by simp [(q.foreign u).2.2.symm,(q.foreign u).1])]

/-- Every contact with a lateral replacement, away from its row
and off the common face, uses precisely the tip, one base point
and the tail of that row. -/
theorem Slope.parts (q : Slope M F U B I e d tail wing x)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I)
    (h : H.card = 4) (l : Touch H (wing i)) (no : ¬insert x B ⊆ H)
    (f : ¬Touch H (bar B i (tail i))) :
    x ∈ H ∧ tail i ∈ H ∧ i ∉ H ∧ ∃ b ∈ B, b ∈ H := by
  obtain ⟨a,g,k⟩ := blocker (sz _ (m.1 (q.row u))) h (q.on_support u) f l
  rw [q.formula _ u] at l
  refine ⟨a,?_,g,hit_bar h l⟩
  by_contra t
  apply no
  intro y j
  have yne : y ≠ tail i := by
    intro z
    have r := mem_insert.mp j
    exact r.elim (fun e => q.no_tail _ u (e.symm.trans z))
      (fun e => (q.foreign u).2.1 (z ▸ e))
  exact l.symm.keep (mem_bar.mpr (.inl rfl)) t (mem_insert_of_mem j) yne

theorem Slope.single (q : Slope M F U B I e d tail wing x)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I)
    (h : H.card = 4) (l : Touch H (bar B e i)) (p : Touch H (wing j))
    (no : ¬insert x B ⊆ H) (hu : ¬Touch H U)
    (hr : ∀ a ∈ I, ¬Touch H (bar B a (tail a))) : False := by
  obtain ⟨e',i',_,_,b,t,w⟩ := q.at_contact m sz u h l hu (hr _ u)
  obtain ⟨x',j',_⟩ := q.parts m sz v h p no (hr _ v)
  have f : H = {b,e,x,i} := four_eq h w e' x' i' (fun a => q.first (a ▸ t))
    (fun a => q.off (a ▸ t)) (fun a => (q.foreign u).1 (a ▸ t))
    (fun a => q.out (a ▸ q.root_tip.1)) (fun a => q.index _ u (a ▸ q.root_tip.1))
    (fun a => q.missingIndex (a.symm ▸ u))
  rw [f] at j'
  have r := q.outer _ v
  have s := q.side _ v
  have g := q.no_tail _ v
  have b' := q.core t
  have e₀ := q.root_tip.1
  simp only [mem_insert,mem_singleton] at j'
  grind

end Sauer.Anchors
