import AnclClean

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
variable {G₁ G₂ : Finset α}
theorem supported_face (l : Light M F p) (e : T ∈ budget M F p) : faceOf p ⊆ T := by
  obtain ⟨_,_,_,x,y⟩ := exactly_free l
  rw [y] at e
  rw [x]
  exact (entry.mp e).2

theorem connector_of_two (e : T ∈ overlap F M) (l : (contacts M T).card ≤ 2)
    (i : U ∈ contacts M T) (j : N ∈ contacts M T) (n : U ≠ N) :
    Connector M F U N T := by
  refine ⟨(mem_overlap.mp e).1,(mem_overlap.mp e).2.1,?_⟩
  exact (eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr j))
    (by simpa [n] using l)).symm

theorem CleanEntry.normal (a : Bounds M F) (b : Sound M F w) (v : Full M F w Q) (r : CleanEntry M F w Q)
    (f : NoTrail w Q) : Direct M F atRow faceOf Q := by
  have pos := r.positions a b v
  refine ⟨pos,?_⟩
  intro p i q j n
  obtain ⟨T,k|k|⟨U,P,t⟩⟩ := v.2.2 _ i _ j n
  · have x := (k.in_clan b).1.2
    have d := (r.free _ i).1
    rw [x,k.1.2] at d
    omega
  · obtain ⟨o,g,l⟩ := k.supplies b
    have z := connector_of_two k.1 (r.exact_normal f _ i _ j _ k)
      (supply_contact a.maximum a.uniform o) (supply_contact a.maximum a.uniform g) l
    have sub := union_subset (supported_face (r.free _ i) o.2) (supported_face (r.free _ j) g.2)
    have c := pos.face_size a.maximum a.uniform i
    have d := pos.face_size a.maximum a.uniform j
    have ne : faceOf p ≠ faceOf q := by
      intro e
      have g : faceOf p ⊆ q.1 := e.symm ▸ pos.face_sub j
      exact l (a.maximum.2.1 _ (pos.member _ i) _ (pos.member _ j)
        (touching_face ((a.uniform _ (a.maximum.1 (pos.member _ i))).trans
          (a.uniform _ (a.maximum.1 (pos.member _ j))).symm)
          (by rw [c,a.uniform _ (a.maximum.1 (pos.member _ i))]) (pos.face_sub i) g))
    have low : 4 ≤ (faceOf p ∪ faceOf q).card := by
      apply lt_of_eq_of_lt c.symm
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨subset_union_left,fun y => ne ?_⟩
      exact (eq_of_subset_of_card_le (show faceOf q ⊆ faceOf p from y.symm ▸ subset_union_right)
        (d.trans c.symm).ge).symm
    rw [eq_of_subset_of_card_le sub ((a.uniform _ z.member).le.trans low)]
    exact z
  exact (f _ i _ j _ _ _ t).elim

end Sauer.Anchors
