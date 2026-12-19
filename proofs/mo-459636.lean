import OMAStatements.S_mo_459636
import Mathlib
open OMA.S_mo_459636 Set
namespace Work
abbrev X := ℕ × ℕ → Bool
def op : A → A → A
| .inl i, .inl j => .inr (i,j)
| _, _ => .inr (0,0)
def q (x : X) : A → ℕ ⊕ Bool := Sum.map id x
def ker {B : Type} [DecidableEq B] (g : A → B) : RelCode := fun p => decide (g p.1 = g p.2)
@[simp] lemma kk {B : Type} [DecidableEq B] (g : A → B) (a b : A) : ker g (a,b) = true ↔ g a = g b := by simp [ker]
lemma congKer {B : Type} [DecidableEq B] (g : A → B) (h : ∀ a b c d, g a = g b → g c = g d → g (op a c) = g (op b d)) : Cong op (ker g) := by
  unfold Cong
  simp only [kk]
  exact ⟨(Setoid.ker g).iseqv,h⟩
set_option maxHeartbeats 2000000 in
lemma auxv {k N : ℕ} (f : ℕ → Fin k) (i j : ℕ) (h : (if i < N then Sum.inl i else Sum.inr (f i)) = (if j < N then Sum.inl j else Sum.inr (f j))) : i = j ∨ (N ≤ i ∧ N ≤ j ∧ f i = f j) := by
  split at h <;> split at h <;> simp_all <;> omega
def color (x : X) : A → Fin 3
| .inl _ => 0
| .inr p => if x p then 1 else 2
lemma good (x : X) (h : ∀ i j, i ≠ j → ∃ k, x (i,k) ≠ x (j,k)) : Para op (ker (q x)) := by
  refine ⟨congKer _ ?_, 3, color x, ?_, ?_⟩
  · intro a b c d hab hcd
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [q, op]
  · intro a b hab
    cases a <;> cases b <;> simp_all [q,color]
  · intro s hs hf a b hab
    have H := hf a b hab
    cases a with
    | inr p => cases b with
      | inr t => cases e : x p <;> cases e' : x t <;> simp_all [color,q]
      | inl j => cases e : x p <;> simp_all [color,q]
    | inl i => cases b with
      | inr t => cases e : x t <;> simp_all [color,q]
      | inl j =>
        by_cases hij : i = j
        · simp [hij]
        obtain ⟨k,hk⟩ := h i j hij
        have hh := hf _ _ (hs.2 _ _ _ _ hab (hs.1.refl (Sum.inl k)))
        cases e : x (i,k) <;> cases e' : x (j,k) <;> simp_all [op,color]
set_option maxHeartbeats 1500000 in
lemma bad (x : X) (N : ℕ) (hx : ∀ i j, N ≤ i ∨ N ≤ j → x (i,j) = false) : ¬ Para op (ker (q x)) := by
  rintro ⟨_,k,f,hf,hm⟩
  let v (i : ℕ) : ℕ ⊕ Fin k := if i < N then .inl i else .inr (f (.inl i))
  let g : A → (ℕ ⊕ Fin k) ⊕ Bool := Sum.map v x
  have comp (i j u w : ℕ) (h : v i = v j) (h' : v u = v w) : x (i,u) = x (j,w) := by
    rcases auxv (N := N) (fun t => f (.inl t)) i j h with rfl|⟨hi,hj,-⟩
    · rcases auxv (N := N) (fun t => f (.inl t)) u w h' with rfl|⟨hu,hw,-⟩
      · rfl
      · rw [hx _ _ (.inr hu), hx _ _ (.inr hw)]
    · rw [hx _ _ (.inl hi), hx _ _ (.inl hj)]
  have cg : Cong op (ker g) := by
    apply congKer
    intro a b c d hab hcd
    cases a <;> cases b <;> cases c <;> cases d <;> simp [g,op] at hab hcd ⊢ <;> first | contradiction | exact comp _ _ _ _ hab hcd
  have sub : ∀ a b, ker g (a,b) = true → f a = f b := by
    intro a b hh
    cases a with
    | inr p => cases b with
      | inl j => simp [g] at hh
      | inr t => apply hf; simpa [q,g] using hh
    | inl i => cases b with
      | inr p => simp_all [g]
      | inl j =>
        simp [g,v] at hh
        split at hh <;> split at hh <;> simp_all
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f (.inl (N+n)))
  have ht := hm _ cg sub (.inl (N+i)) (.inl (N+j)) (by simp [g,v,he])
  simp_all [q]
lemma cont : Continuous (fun x : X => ker (q x)) := by
  apply continuous_pi
  rintro ⟨a,b⟩
  cases a <;> cases b <;> simp [ker,q] <;> try exact continuous_const
  rename_i p t
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => decide (p.1 = p.2))).comp ((continuous_apply (A := fun _ : ℕ × ℕ => Bool) p).prodMk (continuous_apply t))

def D (p : ℕ × ℕ) : Set X := {x | p.1 = p.2 ∨ ∃ k, x (p.1,k) ≠ x (p.2,k)}
lemma od (p) : IsOpen (D p) := by
  simp only [D, setOf_or, setOf_exists]
  apply IsOpen.union
  · by_cases h : p.1 = p.2 <;> simp [h]
  · apply isOpen_iUnion; intro k; exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)
lemma basis {U : Set X} (hu : IsOpen U) (hn : U.Nonempty) : ∃ (x : X) (N : ℕ), ∀ y : X, (∀ i j, i < N → j < N → y (i,j) = x (i,j)) → y ∈ U := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨I,u,hi,hs⟩ := isOpen_pi_iff.mp hu x hx
  let N := ∑ p ∈ I, (p.1+p.2+1)
  refine ⟨x,N,fun y hy => hs ?_⟩
  rintro ⟨i,j⟩ h
  have H : i+j+1 ≤ N := Finset.single_le_sum (f := fun p : ℕ × ℕ => p.1+p.2+1) (fun _ _ => Nat.zero_le _) h
  rw [hy i j (by omega) (by omega)]; exact (hi _ h).2
lemma dd (p) : Dense (D p) := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨x,N,H⟩ := basis hu hn
  let y : X := fun t => if t.2 = N then decide (t.1 = p.1) else x t
  refine ⟨y,H _ (by intros; simp [y, Nat.ne_of_lt, *]), ?_⟩
  by_cases h : p.1 = p.2
  · exact Or.inl h
  · exact Or.inr ⟨N,by simp [y,Ne.symm h]⟩
end Work
open Work
theorem OMA.solution : type_of% @OMA.S_mo_459636.main := by
  classical
  refine ⟨⟨Denumerable.eqv A⟩,op,?_⟩
  rintro ⟨F,hF,he⟩
  let V (n : ℕ) : Set X := ((fun x : X => ker (q x)) ⁻¹' F n)ᶜ
  have vo (n) : IsOpen (V n) := ((hF n).preimage cont).isOpen_compl
  have vd (n) : Dense (V n) := by
    apply dense_iff_inter_open.mpr
    intro U hu hn
    obtain ⟨x,N,H⟩ := basis hu hn
    let y : X := fun p => if p.1 < N ∧ p.2 < N then x p else false
    refine ⟨y,H _ (by intros; simp [y, *]),fun hy => bad y N (by intro i j h; rcases h with h|h <;> simp [y, Nat.not_lt.mpr h]) ?_⟩
    change ker (q y) ∈ {r | Para op r}
    rw [he]; exact mem_iUnion.mpr ⟨n,hy⟩
  let W (p : ℕ × ℕ) := D p ∩ V p.1
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (f := W) (fun p => (od p).inter (vo _)) (fun p => dense_iff_inter_open.mpr (by
    intro U hu hn
    obtain ⟨y,hy⟩ := dense_iff_inter_open.mp (vd p.1) _ (hu.inter (od p)) (dense_iff_inter_open.mp (dd p) U hu hn)
    exact ⟨y,hy.1.1,hy.1.2,hy.2⟩))).nonempty
  have H := mem_iInter.mp hx
  have G := good x (fun i j h => ((H (i,j)).1).resolve_left h)
  change ker (q x) ∈ {r | Para op r} at G
  rw [he,mem_iUnion] at G
  obtain ⟨n,hn⟩ := G
  exact (H (n,0)).2 hn
