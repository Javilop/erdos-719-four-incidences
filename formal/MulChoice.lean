import MulOpposite

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q : Slot α}

def Supplied (M F : Family α) (T : Finset α) (p : Slot α) : Prop :=
  p ∈ slots M F ∧ T ∈ budget M F p

/-- At three and four marks the individual contact is a record. -/
structure Receiver (M F : Family α) (T : Finset α) (p : Slot α) : Prop where
  row : p.1 ∈ M
  many : 3 ≤ (marks M F p.1).card
  fixed : ∃ d ∈ marks M F p.1, p.2 = {d} ∧ T ∈ entries F M p.1 d

theorem Receiver.not_live (r : Receiver M F T p) : p ∉ slots M F := by
  intro h
  obtain ⟨d,g,eq,_⟩ := r.fixed
  have t := (tag_recovers h (show d ∈ p.2 by simp [eq])).2.1
  have c := t.resolve_left (not_not.mpr g)
  have := r.many
  omega

def Usable (M F : Family α) (T : Finset α) (q : Slot α) : Prop :=
  Supplied M F T q ∨ Receiver M F T q

theorem Usable.row (u : Usable M F T q) : q.1 ∈ M := by
  rcases u with h|h
  · exact row_live h.1
  exact h.row

theorem Usable.hole (u : Usable M F T q) :
    ∃ d ∈ q.1, T ∈ entries F M q.1 d := by
  rcases u with ⟨h,e⟩|r
  · obtain ⟨d,a,v⟩ := debit.mp e
    exact ⟨d,(tag_recovers h a).1,v⟩
  obtain ⟨d,a,_,v⟩ := r.fixed
  exact ⟨d,mark_sub a,v⟩

theorem Usable.living (u : Usable M F T q) (h : q ∈ slots M F) :
    Supplied M F T q :=
  u.resolve_right (fun r => r.not_live h)

theorem Usable.passive (u : Usable M F T q) (h : q ∉ slots M F) :
    Receiver M F T q :=
  u.resolve_left fun f => h f.1

theorem owner_entry (ov : T ∈ overlap F M) (o : Owner U T d y) :
    T ∈ entries F M U d := entry.mpr ⟨ov,coord_subset o⟩

theorem extract_end (ov : T ∈ overlap F M) (hu : U ∈ M) (o : Owner U T d y) :
    ∃ q, q.1 = U ∧ Usable M F T q := by
  by_cases f : Flexible F M U d
  · exact ⟨tag M F U d,rfl,.inl ⟨tag_live hu o.hole f,charge_tag (owner_entry ov o)⟩⟩
  have ma : d ∈ marks M F U := by
    by_contra n
    exact f (.inl n)
  have high : 3 ≤ (marks M F U).card := by
    by_contra! h
    exact f (.inr (by omega))
  exact ⟨(U,{d}),rfl,.inr ⟨hu,high,d,ma,rfl,owner_entry ov o⟩⟩

structure Choice (M F : Family α) (T : Finset α) (p q : Slot α) : Prop where
  first : Supplied M F T p
  second : Usable M F T q
  apart : p.1 ≠ q.1

abbrev Panel (α : Type*) := Finset α → Slot α × Slot α

def Selects (M F : Family α) (s : Panel α) : Prop :=
  ∀ T ∈ overlap F M, Choice M F T (s T).1 (s T).2

theorem choose_contacts (m : MaximalSize F M) (sz : Uniform k F) :
    ∃ s : Panel α, Selects M F s := by
  classical
  have make : ∀ T : Finset α, ∃ i : Slot α × Slot α,
      T ∈ overlap F M → Choice M F T i.1 i.2 := by
    intro T
    by_cases h : T ∈ overlap F M
    · obtain ⟨U,u,V,v,ne,d,y,e,z,o,g,w⟩ := two_contacts m sz h
      obtain ⟨q,rfl,b⟩ := extract_end h v w
      exact ⟨(tag M F U d,q),fun _ =>
        ⟨⟨tag_live u o.hole g,charge_tag (owner_entry h o)⟩,b,ne⟩⟩
    exact ⟨((∅,∅),(∅,∅)),fun t => (h t).elim⟩
  choose s a using make
  exact ⟨s,a⟩

theorem retarget (m : MaximalSize F M) (sz : Uniform k F) (ov : T ∈ overlap F M)
    (s : Supplied M F T p) (tv : V ∈ contacts M T) (ne : p.1 ≠ V) :
    ∃ q, q.1 = V ∧ Choice M F T p q := by
  obtain ⟨h,k⟩ := in_contact.mp tv
  obtain ⟨f,n,_⟩ := mem_overlap.mp ov
  obtain ⟨d,y,o⟩ := outside m sz h f n k
  obtain ⟨q,rfl,u⟩ := extract_end ov h o
  exact ⟨q,rfl,s,u,ne⟩

end Sauer.FourUse
