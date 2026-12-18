import OMAStatements.S_mo_498107
import Mathlib
open OMA.S_mo_498107 Set
namespace RJ
variable {A : Type}
private theorem cont (p : F A) : Continuous (fun v : Val A => ev v p) := by
 induction p with
 | atom a => exact continuous_subtype_val.comp (continuous_apply a)
 | bot => exact continuous_const
 | neg p h => exact continuous_const.sub h
 | plus p q h k => exact continuous_const.min (h.add k)
private theorem compactM (T : Set (F A)) : IsCompact (models T) := by
 have h : models T = ⋂ p ∈ T, {v | ev v p = 1} := by ext; simp [models]
 rw [h]; exact (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (cont p) continuous_const).isCompact
private theorem bounds (v : Val A) (p : F A) : 0 ≤ ev v p ∧ ev v p ≤ 1 := by
 induction p with
 | atom a => exact (v a).property
 | bot => norm_num [ev]
 | neg p h => simp only [ev]; constructor <;> linarith
 | plus p q h k =>
   simp only [ev]
   constructor
   · exact le_min (by norm_num) (add_nonneg h.1 k.1)
   · exact min_le_left 1 _
private def dbl (p : F A) := F.plus p p
private def hi (p : F A) := F.neg (dbl (.neg p))
private theorem ramp (n : ℕ) (k : ℕ) (p : F A) : ∃ q : F A, ∀ v, ev v q = max 0 (min 1 ((2:ℝ)^n * ev v p - k)) := by
 induction n generalizing k with
 | zero => cases k with
           | zero => refine ⟨p, fun v => ?_⟩; simp [min_eq_right (bounds v p).2, max_eq_right (bounds v p).1]
           | succ k => refine ⟨.bot, fun v => ?_⟩; simp only [ev,pow_zero,one_mul,Nat.cast_succ]; have := (bounds v p).2; have := Nat.cast_nonneg (α := ℝ) k; grind
 | succ n ih => obtain ⟨q,h⟩ := ih (k/2)
                have hk : k = 2*(k/2) + k%2 := by omega
                have he : (k:ℝ) = 2*((k/2:ℕ):ℝ) + ((k%2:ℕ):ℝ) := by exact_mod_cast hk
                rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with e|e
                · refine ⟨dbl q, fun v => ?_⟩; rw [e] at he; simp only [dbl,ev,h,pow_succ]; push_cast at he; grind <;> linarith
                · refine ⟨hi q, fun v => ?_⟩; rw [e] at he; simp only [hi,dbl,ev,h,pow_succ]; push_cast at he; grind <;> linarith
private theorem ordered (x y : Val A) (p : F A) (hlt : ev x p < ev y p) : ∃ q : F A, ev x q = 0 ∧ ev y q = 1 := by
 obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2/(ev y p - ev x p)) (by norm_num : (1:ℝ)<2)
 have hd := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
 let k := ⌈(2:ℝ)^n * ev x p⌉₊
 have h1 := Nat.le_ceil ((2:ℝ)^n * ev x p)
 have h2 := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^n * ev x p from mul_nonneg (by positivity) (bounds x p).1)
 obtain ⟨q,h⟩ := ramp n k p
 refine ⟨q, ?_, ?_⟩ <;> rw [h] <;> dsimp [k] <;> grind <;> nlinarith
private theorem pairsep {x y : Val A} (h : x ≠ y) : ∃ q : F A, ev x q = 1 ∧ ev y q = 0 := by
 obtain ⟨a,ha⟩ : ∃ a, ((x a):ℝ) ≠ y a := by by_contra! hn; exact h (funext fun a => Subtype.ext (hn a))
 rcases lt_or_gt_of_ne ha with hl|hl
 · obtain ⟨q,hx,hy⟩ := ordered x y (.atom a) hl
   exact ⟨.neg q, by simp [ev,hx], by simp [ev,hy]⟩
 · obtain ⟨q,hy,hx⟩ := ordered y x (.atom a) hl
   exact ⟨q,hx,hy⟩
private theorem cover {K : Set (Val A)} (hc : IsCompact K) (P : F A → Prop) (hbot : P .bot) (hadd : ∀ p q, P p → P q → P (.plus p q)) (hh : ∀ x ∈ K, ∃ p, P p ∧ 1/2 < ev x p) : ∃ q, P q ∧ ∀ x ∈ K, ev x q = 1 := by
 classical
 let U (p : {p // P p}) := {x : Val A | 1/2 < ev x p.val}
 obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun p => isOpen_lt continuous_const (cont p.val)) (by intro x hx; obtain ⟨p,hp,hv⟩ := hh x hx; exact mem_iUnion.mpr ⟨⟨p,hp⟩,hv⟩)
 have aux (t : Finset {p // P p}) : ∃ q, P q ∧ ∀ x, (∃ i ∈ t, x ∈ U i) → ev x q = 1 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨.bot,hbot,by simp⟩
  | insert i t hi ih => obtain ⟨q,hq,h⟩ := ih
                        refine ⟨.plus (dbl i.val) q,hadd _ _ (hadd _ _ i.property i.property) hq,?_⟩
                        intro x ⟨j,hj,hx⟩; simp only [Finset.mem_insert] at hj
                        rcases hj with rfl|hj
                        · change 1/2 < ev x j.val at hx; simp only [ev,dbl]; have := (bounds x q).1; grind
                        · rw [ev,h x ⟨j,hj,hx⟩]; have := (bounds x (dbl i.val)).1; grind
 obtain ⟨q,hq,h⟩ := aux s
 exact ⟨q,hq,fun x hx => h x (by simpa using hs hx)⟩
end RJ
open RJ
theorem OMA.solution : type_of% @OMA.S_mo_498107.main := by
 classical
 intro A B C T U _ _ hn
 let K := (fun v : Val (A ⊕ B) => v ∘ Sum.inl) '' models T
 let L := (fun v : Val (A ⊕ C) => v ∘ Sum.inl) '' models U
 have hk : IsCompact K := (compactM T).image (continuous_pi fun a => continuous_apply _)
 have hl : IsCompact L := (compactM U).image (continuous_pi fun a => continuous_apply _)
 have hinter : ∃ x ∈ K, x ∈ L := by
  by_contra! no
  apply hn
  let P := fun p : F A => ∀ y ∈ L, ev y p = 0
  obtain ⟨p,hp,h⟩ := cover hk P (by intro y hy; rfl) (by intro p q hp hq y hy; simp [ev,hp y hy,hq y hy]) (by
   intro x hx
   obtain ⟨q,hq,h⟩ := cover hl (fun q => ev x q = 0) rfl (by intro p q hp hq; simp [ev,hp,hq]) (by intro y hy; obtain ⟨q,h1,h2⟩ := pairsep (show y ≠ x from fun e => no x hx (e ▸ hy)); exact ⟨q,h2,by linarith⟩)
   exact ⟨.neg q,fun y hy => by simp [ev,h y hy],by simp [ev,hq]; norm_num⟩)
  exact ⟨p,fun v hv => h _ ⟨v,hv,rfl⟩,fun w hw => hp _ ⟨w,hw,rfl⟩⟩
 obtain ⟨_,⟨v,hv,rfl⟩,w,hw,he⟩ := hinter
 refine ⟨Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr) (w ∘ Sum.inr)),?_,?_⟩
 · convert hv using 1; congr 1; funext x; cases x <;> rfl
 · convert hw using 1; congr 1; funext x; cases x with
   | inl a => exact (congrFun he a).symm
   | inr c => rfl
