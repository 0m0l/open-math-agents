import OMAReductions.R_oeis_a395261_R1
import Mathlib

/- Among 4-dimensional ideals, encode k^3 binary choices on the rank 3k+1 shell.
All smaller ranks together with the selected points form an ideal in a box of side 3k+2.
The fourth coordinate axis avoids the coded points and provides n slots for padding.
Extend the smaller ideal inside its union with the axis to size exactly n; the encoded
subset is recoverable. Taking k proportional to the fourth root of n gives the bound. -/
open Finset
namespace SolidGrowth
lemma between {α : Type*} [Fintype α] [PartialOrder α] {s t : Finset α} (hs : IsLowerSet (s : Set α)) (ht : IsLowerSet (t : Set α)) (hst : s ⊆ t) {n : ℕ} (h1 : s.card ≤ n) (h2 : n ≤ t.card) : ∃ f : Finset α, IsLowerSet (f : Set α) ∧ s ⊆ f ∧ f ⊆ t ∧ f.card = n := by
  classical
  induction n with
  | zero => exact ⟨s,hs,Subset.rfl,hst,by omega⟩
  | succ n ih =>
    by_cases h : s.card = n+1
    · exact ⟨s,hs,Subset.rfl,hst,h⟩
    obtain ⟨f,hf,hsf,hft,hfc⟩ := ih (by omega) (by omega)
    have he : ∃ a : α, a ∈ t ∧ a ∉ f := by
      by_contra! h; have := card_le_card (show t ⊆ f from h); omega
    obtain ⟨a,ha⟩ := exists_minimal_of_wellFoundedLT (fun a => a ∈ t ∧ a ∉ f) he
    refine ⟨insert a f,?_,hsf.trans (subset_insert _ _),insert_subset ha.1.1 hft,by rw [card_insert_of_notMem ha.1.2,hfc]⟩
    intro c b hbc hc
    change c ∈ insert a f at hc; change b ∈ insert a f
    rcases mem_insert.mp hc with rfl|hc
    · by_cases hb : b ∈ f
      · exact mem_insert_of_mem hb
      · exact mem_insert.mpr (.inl (le_antisymm hbc (ha.2 ⟨ht hbc ha.1.1,hb⟩ hbc)))
    · exact mem_insert_of_mem (hf hbc hc)
end SolidGrowth
open Finset
namespace SolidGrowth
abbrev Pt (n : ℕ) := Fin 4 → Fin n
abbrev Id (k : ℕ) := Fin k × Fin k × Fin k
def rank {n} (p : Pt n) : ℕ := (p 0).val + (p 1).val + (p 2).val + (p 3).val
lemma rank_lt {n} {p q : Pt n} (hp : p < q) : rank p < rank q := by
  obtain ⟨hl,hn⟩ := lt_iff_le_not_ge.mp hp
  have h0 := Fin.le_def.mp (hl 0); have h1 := Fin.le_def.mp (hl 1); have h2 := Fin.le_def.mp (hl 2); have h3 := Fin.le_def.mp (hl 3)
  unfold rank; by_contra! h; apply hn; intro i; fin_cases i <;> apply Fin.le_def.mpr <;> dsimp <;> omega

def code {n k : ℕ} (hn : 3*k+1 < n) (i : Id k) : Pt n :=
  ![⟨1+i.1.val,by have := i.1.isLt; omega⟩,⟨i.2.1.val,by have := i.2.1.isLt; omega⟩,⟨i.2.2.val,by have := i.2.2.isLt; omega⟩,⟨3*k-(i.1.val+i.2.1.val+i.2.2.val),by omega⟩]
lemma code_rank {n k} (hn : 3*k+1 < n) (i : Id k) : rank (code hn i) = 3*k+1 := by
  simp [rank,code]; have := i.1.isLt; have := i.2.1.isLt; have := i.2.2.isLt; omega
lemma code_inj {n k} (hn : 3*k+1 < n) : Function.Injective (code hn) := by
  intro i j h
  have h0 := congrArg (fun p : Pt n => (p 0).val) h; have h1 := congrArg (fun p : Pt n => (p 1).val) h; have h2 := congrArg (fun p : Pt n => (p 2).val) h
  simp [code] at h0 h1 h2
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
end SolidGrowth
open Finset
namespace SolidGrowth
noncomputable def sm {n k : ℕ} (hn : 3*k+1 < n) (B : Finset (Id k)) : Finset (Pt n) := by classical exact (univ.filter (rank · < 3*k+1)) ∪ B.image (code hn)
noncomputable def ax (n : ℕ) : Finset (Pt n) := by classical exact univ.filter (fun p => (p 0).val=0 ∧ (p 1).val=0 ∧ (p 2).val=0)
lemma sm_mem {n k} (hn : 3*k+1 < n) {B : Finset (Id k)} {p} : p ∈ sm hn B ↔ rank p < 3*k+1 ∨ ∃ i ∈ B, code hn i = p := by classical simp [sm]
lemma sm_rank {n k} (hn : 3*k+1 < n) {B : Finset (Id k)} {p} (hp : p ∈ sm hn B) : rank p ≤ 3*k+1 := by
  rcases (sm_mem hn).mp hp with h|⟨i,_,rfl⟩; exact h.le; exact (code_rank hn i).le
lemma sm_lower {n k} (hn : 3*k+1 < n) (B : Finset (Id k)) : IsLowerSet ((sm hn B : Finset _) : Set (Pt n)) := by
  intro q p hp hq; obtain h|rfl := hp.lt_or_eq; exact (sm_mem hn).mpr (.inl ((rank_lt h).trans_le (sm_rank hn hq))); exact hq
lemma ax_lower {n} : IsLowerSet ((ax n : Finset _) : Set (Pt n)) := by
  intro q p h hq; change q ∈ ax n at hq; change p ∈ ax n
  simp [ax] at hq ⊢; have h0 := Fin.le_def.mp (h 0); have h1 := Fin.le_def.mp (h 1); have h2 := Fin.le_def.mp (h 2); omega
lemma sm_card {n k} (hn : 3*k+1 < n) (B : Finset (Id k)) : (sm hn B).card ≤ (3*k+2)^4 := by
  let f : (sm hn B) → (Fin 4 → Fin (3*k+2)) := fun p i => ⟨(p.val i).val, by
    have hr := sm_rank hn p.property; unfold rank at hr; fin_cases i <;> dsimp <;> omega⟩
  have hf : Function.Injective f := by intro a b h; apply Subtype.ext; funext i; apply Fin.ext; exact congrArg (fun p : Fin 4 → Fin (3*k+2) => (p i).val) h
  simpa using Fintype.card_le_of_injective f hf
lemma ax_card {n : ℕ} (hn : 0 < n) : n ≤ (ax n).card := by
  let f : Fin n → ax n := fun i => ⟨![⟨0,hn⟩,⟨0,hn⟩,⟨0,hn⟩,i], by simp [ax]⟩
  have hf : Function.Injective f := fun a b h => congrArg (fun p : ax n => p.val 3) h
  simpa using Fintype.card_le_of_injective f hf
lemma code_mem {n k} (hn : 3*k+1 < n) (B : Finset (Id k)) (i : Id k) : code hn i ∈ sm hn B ↔ i ∈ B := by rw [sm_mem,code_rank]; simp [(code_inj hn).eq_iff]
end SolidGrowth
open Finset OMA.S_oeis_a395261
namespace SolidGrowth
lemma count_lb {k n : ℕ} (h : (3*k+2)^4 ≤ n) : 2^(k^3) ≤ solidPartitions n := by
  classical
  have hn : 3*k+1 < n := by have : 3*k+2 ≤ (3*k+2)^4 := le_self_pow (by omega) (by decide); omega
  let valid := {f : Finset (Pt n) | f.card = n ∧ IsLowerSet (f : Set (Pt n))}
  have he (B : Finset (Id k)) : ∃ f : valid, ∀ i, code hn i ∈ f.val ↔ i ∈ B := by
    let s := sm hn B; let t := s ∪ ax n
    have hl : IsLowerSet (t : Set (Pt n)) := by simpa [t, coe_union] using (sm_lower hn B).union (ax_lower (n:=n))
    obtain ⟨f, hf,hsf,hft,hfc⟩ := between (sm_lower hn B) hl (subset_union_left (s₂ := ax n)) ((sm_card hn B).trans h) ((ax_card (by omega : 0 < n)).trans (card_le_card (subset_union_right (s₁ := s))))
    refine ⟨⟨f,hfc,hf⟩,fun i => ⟨fun hm => ?_,fun hi => hsf ((code_mem hn B i).mpr hi)⟩⟩
    rcases mem_union.mp (hft hm) with hs|ha
    · exact (code_mem hn B i).mp hs
    · simpa [ax,code] using ha
  choose f hf using he
  have hinj : Function.Injective f := by intro a b hab; ext i; rw [←hf a i,hab,hf b i]
  have hh := Fintype.card_le_of_injective f hinj
  change 2^(k^3) ≤ valid.ncard
  rw [← Set.fintypeCard_eq_ncard valid]
  simpa only [Fintype.card_finset,Fintype.card_prod,Fintype.card_fin,show k^3=k*(k*k) by ring] using hh
end SolidGrowth
open Real Filter OMA.S_oeis_a395261
open scoped Topology
namespace SolidGrowth
lemma finish (hb : ∀ {k n : ℕ}, (3*k+2)^4 ≤ n → 2^(k^3) ≤ solidPartitions n) : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c ≤ log (solidPartitions n) / (n:ℝ)^(3/4:ℝ) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / 4096,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (65536:ℕ)] with n hn
  let r := (n:ℝ) ^ (1/4:ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ^ 4 = n := by dsimp [r]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have hnR : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have h16 : 16 ≤ r := by by_contra! h; have := pow_lt_pow_left₀ h hr0 (by decide : 4 ≠ 0); norm_num at this; linarith
  let k := ⌊r/8⌋₊
  have hk : (k:ℝ) ≤ r/8 := Nat.floor_le (by positivity)
  have hk' : r/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : (3*k+2)^4 ≤ n := by exact_mod_cast (show ((3:ℝ)*k+2)^4 ≤ (n:ℝ) by rw [←hr]; gcongr; linarith)
  have hp : (0:ℝ) < (2:ℝ)^(k^3) := by positivity
  have hlogb := Real.log_le_log hp (show (2:ℝ)^(k^3) ≤ solidPartitions n by exact_mod_cast hb hkn)
  rw [Real.log_pow,Nat.cast_pow] at hlogb
  have h3 : (n:ℝ)^(3/4:ℝ) = r^3 := by dsimp [r]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  rw [h3,le_div_iff₀ (by positivity : 0 < r^3)]
  have hcube : r^3 ≤ (16*(k:ℝ))^3 := by gcongr; linarith
  nlinarith only [mul_le_mul_of_nonneg_right hcube hlog.le,hlogb]
end SolidGrowth
theorem OMA.solution : OMA.R_oeis_a395261_R1.H2 := SolidGrowth.finish SolidGrowth.count_lb
