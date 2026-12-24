import OMAStatements.S_oeis_a396188

-- Every power of two appears in A394166.
-- @brennanmceachran, Left to Solve, December 2026.
-- If one bit is missing, rarity propagates along an arithmetic progression.
-- On six intervening columns, the knight rule then forces a positive total
-- score up to a polynomial error in the log of the prefix length. Deletion
-- of bits forces the same score to be nonpositive in every prefix.
-- The small integer certificate is checked directly by the kernel.


-- Prefix closure under deleting bits was also observed in desk note 2207117
-- by @survexman. We prove it directly from the greedy definition.
namespace Knight
open Finset OMA.S_oeis_a396188
def bits (x : ℕ) := x.bitIndices.toFinset
def code (s : Finset ℕ) := ((s.sort (· ≤ ·)).map (fun i => 2^i : ℕ → ℕ)).sum
lemma mem_bits {x i : ℕ} : i ∈ bits x ↔ x.testBit i := by simp [bits]
lemma bits_code (s : Finset ℕ) : bits (code s) = s := by
  unfold bits code
  rw [Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, sort_toFinset]

lemma val_le {x y : ℕ} (h : bits x ⊆ bits y) : x ≤ y :=
  Nat.le_of_testBit fun _ hi => mem_bits.mp (h (mem_bits.mpr hi))

lemma bits_injective : Function.Injective bits := by
  intro x y h
  exact le_antisymm (val_le h.le) (val_le h.ge)

noncomputable def B (t : ℕ) := bits (a t)
def Free (t j : ℕ) : Prop :=
  (∀ i ∈ bits ((terms t).getD 0 0), i + 2 ≠ j ∧ j + 2 ≠ i) ∧
  (∀ i ∈ bits ((terms t).getD 1 0), i + 1 ≠ j ∧ j + 1 ≠ i)

lemma compat_iff (t x : ℕ) :
    Ok1 ((terms t).getD 0 0) x ∧ Ok2 ((terms t).getD 1 0) x ↔
      ∀ j ∈ bits x, Free t j := by
  simp only [Free,mem_bits,Ok1,Ok2]
  constructor
  · rintro ⟨h1,h2⟩ j hj
    constructor
    · intro i hi
      exact ⟨fun he => (h1 i).1 ⟨hi,he.symm ▸ hj⟩,fun he => (h1 j).2 ⟨he.symm ▸ hi,hj⟩⟩
    · intro i hi
      exact ⟨fun he => (h2 i).1 ⟨hi,he.symm ▸ hj⟩,fun he => (h2 j).2 ⟨he.symm ▸ hi,hj⟩⟩
  · intro h
    exact ⟨fun k => ⟨fun ⟨hk,hl⟩ => (h _ hl).1 _ hk |>.1 rfl,
      fun ⟨hk,hl⟩ => (h _ hl).1 _ hk |>.2 rfl⟩,
      fun k => ⟨fun ⟨hk,hl⟩ => (h _ hl).2 _ hk |>.1 rfl,
      fun ⟨hk,hl⟩ => (h _ hl).2 _ hk |>.2 rfl⟩⟩

lemma mem_terms (t x : ℕ) : x ∈ terms t ↔ ∃ u < t, a u = x := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    change x ∈ a t :: terms t ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl|⟨u,hu,rfl⟩)
      · exact ⟨t,by omega,rfl⟩
      · exact ⟨u,by omega,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      by_cases he : u = t
      · exact Or.inl (congrArg a he)
      · exact Or.inr ⟨u,by omega,rfl⟩

def eligible (t : ℕ) : Set ℕ :=
  {x | x ∉ terms t ∧ Ok1 ((terms t).getD 0 0) x ∧ Ok2 ((terms t).getD 1 0) x}

lemma usable (t : ℕ) : a t ∈ eligible t := by
  apply Nat.sInf_mem (s:=eligible t)
  let M := ((terms t).toFinset.sup id) + (terms t).getD 0 0 + (terms t).getD 1 0 + 3
  refine ⟨2^M, ?_, (compat_iff t _).mpr ?_⟩
  · intro hx
    have hu : 2^M ≤ (terms t).toFinset.sup id := le_sup (f:=id) (List.mem_toFinset.mpr hx)
    have hp : M < 2^M := Nat.lt_two_pow_self
    unfold M at *
    omega
  · intro j hj
    have hj' : j = M := by simpa [bits] using hj
    subst j
    constructor <;> intro i hi <;>
      have ht := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi) <;>
      have hp : i < 2^i := Nat.lt_two_pow_self <;>
      unfold M <;> omega

lemma injective_a : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim ((usable j).1 ((mem_terms _ _).mpr ⟨i,hl,he⟩))
  · exact hl
  · exact False.elim ((usable i).1 ((mem_terms _ _).mpr ⟨j,hl,he.symm⟩))

lemma rowFree {t j : ℕ} (hj : j ∈ B t) : Free t j :=
  (compat_iff t _).mp (usable t).2 j hj

lemma prior {t x : ℕ} (hx : x ≤ a t) (hf : ∀ j ∈ bits x, Free t j) :
    ∃ u ≤ t, a u = x := by
  by_cases h : x ∈ terms t
  · obtain ⟨u,hu,he⟩ := (mem_terms _ _).mp h
    exact ⟨u,hu.le,he⟩
  · exact ⟨t,le_rfl,le_antisymm (Nat.sInf_le (s:=eligible t)
      ⟨h,(compat_iff _ _).mpr hf⟩) hx⟩

lemma submask {t : ℕ} {s : Finset ℕ} (hs : s ⊆ B t) : ∃ u ≤ t, B u = s := by
  have hh : bits (code s) ⊆ bits (a t) := by rw [bits_code]; exact hs
  obtain ⟨u,hu,he⟩ := prior (val_le hh) (fun _ hj => rowFree (hh hj))
  exact ⟨u,hu,by rw [B,he,bits_code]⟩

end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

lemma B_injective : Function.Injective B := fun _ _ h => injective_a (bits_injective h)

lemma capacity {t m : ℕ} (ht : t < 2^m) {S : Finset ℕ}
    (hsub : ∀ s ⊆ S, ∃ u ≤ t, B u = s) : S.card ≤ m := by
  have h : S.powerset ⊆ (range (2^m)).image B := by
    intro s hs
    obtain ⟨u,hu,he⟩ := hsub _ (mem_powerset.mp hs)
    exact mem_image.mpr ⟨u, mem_range.mpr (hu.trans_lt ht),he⟩
  have hh := (card_le_card h).trans card_image_le
  rw [card_range, card_powerset] at hh
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hh

def attack (d : ℕ) (A : Finset ℕ) := A.image (· + d) ∪ A.image (· - d)
lemma attack_card (d : ℕ) (A : Finset ℕ) : (attack d A).card ≤ A.card + A.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma outside {d j : ℕ} {A : Finset ℕ} (h : j ∉ attack d A) :
    ∀ i ∈ A, i+d ≠ j ∧ j+d ≠ i := by
  intro i hi
  exact ⟨fun he => h (mem_union_left _ (mem_image.mpr ⟨i,hi,he⟩)),
         fun he => h (mem_union_right _ (mem_image.mpr ⟨i,hi,by omega⟩))⟩

lemma bit_lt {s : Finset ℕ} {j : ℕ} (hs : s ⊆ range j) : code s < 2^j := by
  have eq : bits (2^j) = {j} := by simp [bits]
  apply Nat.lt_of_testBit j
  · rw [Bool.eq_false_iff, Ne, ← mem_bits,bits_code]
    exact fun h => (lt_irrefl j) (mem_range.mp (hs h))
  · rw [← mem_bits,eq,mem_singleton]
  · intro k hk
    apply Bool.eq_iff_iff.mpr
    rw [← mem_bits, ← mem_bits,bits_code,eq,mem_singleton]
    exact iff_of_false (fun h => (not_lt_of_ge hk.le) (mem_range.mp (hs h))) (ne_of_gt hk)

lemma width {t m j : ℕ} (ht : t < 2^m) (hj : j ∈ B t) : j ≤ 5*m := by
  have small : ∀ u < 2^m, (B u).card ≤ m := fun _ hu => capacity hu (fun _ h => submask h)
  let X := bits ((terms t).getD 0 0)
  let Y := bits ((terms t).getD 1 0)
  have hxy : X.card ≤ m ∧ Y.card ≤ m := by
    have hz : (bits 0).card ≤ m := by simp [bits]
    unfold X Y
    match t with
    | 0 => exact ⟨hz,hz⟩
    | 1 => exact ⟨small 0 (by omega),hz⟩
    | n+2 => exact ⟨small (n+1) (by omega),small n (by omega)⟩
  let Q := attack 2 X ∪ attack 1 Y
  have hq : Q.card ≤ 4*m := by
    have ha := (card_union_le (attack 2 X) (attack 1 Y)).trans
      (Nat.add_le_add (attack_card _ _) (attack_card _ _))
    unfold Q
    omega
  have hsmall : (range j \ Q).card ≤ m := by
    apply capacity ht
    intro s hs
    have hl : code s ≤ a t := (bit_lt (hs.trans sdiff_subset)).le.trans
      (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj))
    have hf : ∀ i ∈ bits (code s), Free t i := by
      rw [bits_code]
      intro i hi
      have ho := (mem_sdiff.mp (hs hi)).2
      exact ⟨outside (A:=X) (fun h => ho (mem_union_left _ h)),
             outside (A:=Y) (fun h => ho (mem_union_right _ h))⟩
    obtain ⟨u,hu,he⟩ := prior hl hf
    exact ⟨u,hu,by rw [B,he,bits_code]⟩
  have hh : (range j).card ≤ (range j \ Q).card + Q.card := card_le_card_sdiff_add_card
  rw [card_range] at hh
  omega
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- Polynomial bounds in the logarithm of the prefix length.
def Poly (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ m : ℕ, f m ≤ (m+2)^d
variable {f g : ℕ → ℕ}
lemma Poly.mono (hf : Poly f) (h : ∀ m, g m ≤ f m) : Poly g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun m => (h m).trans (hd m)⟩

lemma Poly.const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a,fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma Poly.id : Poly (fun m => m) := ⟨1,fun m => by simp⟩

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun m => f m * g m) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun m => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha m) (hb m)

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun m => f m + g m) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b + 1,fun m => ?_⟩
  rw [pow_succ]
  have hu := (ha m).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have hv := (hb m).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  exact (Nat.add_le_add hu hv).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))

lemma Poly.shift (hf : Poly f) : Poly (fun m => f (m+1)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨2*a, fun m => (ha _).trans ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

lemma notPoly : ¬ Poly (fun m => 2^m) := by
  rintro ⟨d,hd⟩
  have sq : ∀ n : ℕ, 4 ≤ n → n^2 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ (2:ℕ)]; nlinarith
  let n := d+4
  have hn : 4 ≤ n := by unfold n; omega
  have hl : 2^n + 2 ≤ 2^(n+1) := by
    have h : n < 2^n := Nat.lt_two_pow_self
    rw [pow_succ 2 n]; omega
  have hh := (hd (2^n)).trans (Nat.pow_le_pow_left hl d)
  rw [← pow_mul, pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)] at hh
  have he := (sq _ hn).trans hh
  unfold n at he
  nlinarith

open Classical in
noncomputable def hits (P : ℕ → Prop) (m : ℕ) := (range (2^m)).filter P
def Rare (P : ℕ → Prop) := Poly (fun m => (hits P m).card)
variable {P Q : ℕ → Prop}
lemma mem_hits {m t : ℕ} : t ∈ hits P m ↔ t < 2^m ∧ P t := by
  simp [hits]

lemma Rare.mono (h : Rare P) (e : ∀ t, Q t → P t) : Rare Q := by
  apply Poly.mono h
  intro m
  apply card_le_card
  intro t ht
  exact mem_hits.mpr ((mem_hits.mp ht).imp_right (e t))

lemma Rare.either (h : Rare P) (k : Rare Q) : Rare (fun t => P t ∨ Q t) := by
  apply Poly.mono (Poly.add h k)
  intro m
  refine (card_le_card ?_).trans (card_union_le (hits P m) (hits Q m))
  intro t ht
  simp only [mem_hits,mem_union] at *
  exact and_or_left.mp ht

lemma Rare.shift (h : Rare P) : Rare (fun t => P (t+1)) := by
  apply Poly.mono (Poly.shift h)
  intro m
  apply card_le_card_of_injOn (fun t => t+1) _ (Set.injOn_of_injective Nat.succ_injective)
  intro t ht
  obtain ⟨hl,hp⟩ := mem_hits.mp ht
  exact mem_hits.mpr ⟨by change t+1 < 2^(m+1); rw [pow_succ]; omega,hp⟩

lemma Rare.back (h : Rare (fun t => P (t+1))) : Rare P := by
  apply Poly.mono (Poly.add (Poly.const 1) h)
  intro m
  let T := hits (fun t => P (t+1)) m
  have hs : hits P m ⊆ {0} ∪ T.image Nat.succ := by
    intro t ht
    cases t with
    | zero => simp
    | succ t =>
      obtain ⟨hl,hp⟩ := mem_hits.mp ht
      exact mem_union_right _ (mem_image.mpr ⟨t,mem_hits.mpr ⟨by omega,hp⟩,rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by simp) card_image_le))

end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

def Has (F : Finset ℕ) (t : ℕ) : Prop := F ⊆ B t
def Clean (F : Finset ℕ) (b t : ℕ) : Prop :=
  Has F t ∧ ∀ i ∈ B t, i < b → i ∈ F
def Ready (F : Finset ℕ) (t : ℕ) : Prop := ∀ i ∈ F, Free t i

-- Erase extraneous low bits. Save the old low bits to encode the original.
lemma from_clean {F : Finset ℕ} {b : ℕ} (h : Rare (Clean F b)) : Rare (Has F) := by
  apply Poly.mono (Poly.mul h (Poly.const (2^b)))
  intro m
  let T := hits (Clean F b) m
  have hs : (hits (Has F) m).image B ⊆
      (T ×ˢ (range b).powerset).image (fun p => B p.1 ∪ p.2) := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨hl, hf⟩ := mem_hits.mp ht
    change F ⊆ B t at hf
    obtain ⟨u,hu,he⟩ := submask (t:=t) (union_subset (sdiff_subset (s:=B t) (t:=range b)) hf)
    have hc : Clean F b u := by
      unfold Clean Has
      rw [he]
      exact ⟨subset_union_right,fun i hi hi' => (mem_union.mp hi).resolve_left
        (fun hi => (mem_sdiff.mp hi).2 (mem_range.mpr hi'))⟩
    refine mem_image.mpr ⟨(u,B t ∩ range b),mem_product.mpr
      ⟨mem_hits.mpr ⟨hu.trans_lt hl,hc⟩,mem_powerset.mpr inter_subset_right⟩,?_⟩
    change B u ∪ (B t ∩ range b) = B t
    rw [he]
    ext i
    have := @hf i
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have hh := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ B_injective,card_product,card_powerset,card_range] at hh
  exact hh

lemma replace_high {F : Finset ℕ} {t j : ℕ} (hj : j ∈ B t)
    (hF : ∀ i ∈ F, i < j) (hr : Ready F t) :
    ∃ u ≤ t, B u = (B t).erase j ∪ F := by
  let S := (B t).erase j ∪ F
  have hl : code S < a t := by
    apply Nat.lt_of_testBit j
    · rw [Bool.eq_false_iff,Ne,← mem_bits,bits_code]
      exact fun h => (lt_irrefl j) (hF _ ((mem_union.mp h).resolve_left (notMem_erase _ _)))
    · exact mem_bits.mp hj
    · intro k hk
      apply Bool.eq_iff_iff.mpr
      rw [← mem_bits,← mem_bits,bits_code]
      change k ∈ (B t).erase j ∪ F ↔ k ∈ B t
      simp [ne_of_gt hk, show k ∉ F from fun h => (not_lt_of_ge hk.le) (hF k h)]
  have hf : ∀ i ∈ bits (code S), Free t i := by
    rw [bits_code]
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact rowFree (mem_erase.mp h).2
    · exact hr i h
  obtain ⟨u,hu,he⟩ := prior hl.le hf
  exact ⟨u,hu,by rw [B,he,bits_code]⟩

lemma ready_rare {F : Finset ℕ} (h : Rare (Has F)) : Rare (Ready F) := by
  let b := F.sup id + 1
  have hb : ∀ i ∈ F, i < b := fun _ hi => Nat.lt_succ_of_le (le_sup (f:=id) hi)
  apply Poly.mono ((Poly.const (2^b)).add (Poly.mul h
    ((((Poly.const 5).mul Poly.id).add (Poly.const 1)).mul (Poly.const (2^F.card)))))
  intro m
  let T := hits (Has F) m
  let D := T ×ˢ (range (5*m+1) ×ˢ F.powerset)
  let R : ℕ × ℕ × Finset ℕ → Finset ℕ := fun p => insert p.2.1 ((B p.1 \ F) ∪ p.2.2)
  have hs : (hits (Ready F) m).image B ⊆ (range b).powerset ∪ D.image R := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨hl,hr⟩ := mem_hits.mp ht
    by_cases hsmall : B t ⊆ range b
    · exact mem_union_left _ (mem_powerset.mpr hsmall)
    obtain ⟨j,hj,hb'⟩ := not_subset.mp hsmall
    have hbj : b ≤ j := Nat.le_of_not_lt (fun he => hb' (mem_range.mpr he))
    obtain ⟨u,hu,he⟩ := replace_high hj (fun i hi => (hb i hi).trans_le hbj) hr
    have hf : Has F u := by unfold Has; rw [he]; exact subset_union_right
    refine mem_union_right _ (mem_image.mpr ⟨(u,j,B t ∩ F),mem_product.mpr
      ⟨mem_hits.mpr ⟨hu.trans_lt hl,hf⟩,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (width hl hj)),mem_powerset.mpr inter_subset_right⟩⟩,?_⟩)
    change insert j ((B u \ F) ∪ (B t ∩ F)) = B t
    rw [he]
    ext i
    by_cases hi : i = j
    · subst i; simp [hj]
    · simp only [mem_insert,mem_union,mem_erase,mem_sdiff,mem_inter]
      tauto
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  unfold D at hh
  rw [card_image_of_injective _ B_injective,card_powerset,card_range,
      card_product,card_product,card_range,card_powerset] at hh
  exact hh
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

lemma jump {t i j : ℕ} (hi : i ∈ B t) (hj : j ∈ B (t+1)) :
    i+2 ≠ j ∧ j+2 ≠ i := (rowFree hj).1 i hi
lemma jump₂ {t i j : ℕ} (hi : i ∈ B t) (hj : j ∈ B (t+2)) :
    i+1 ≠ j ∧ j+1 ≠ i := (rowFree hj).2 i hi
lemma free₂ {t j : ℕ}
    (h : ∀ i ∈ B (t+1), i+2 ≠ j ∧ j+2 ≠ i)
    (g : ∀ i ∈ B t, i+1 ≠ j ∧ j+1 ≠ i) : Free (t+2) j := ⟨h,g⟩

lemma has_one {t i : ℕ} : Has {i} t ↔ i ∈ B t := by simp [Has]
lemma has_two {t i j : ℕ} : Has {i,j} t ↔ i ∈ B t ∧ j ∈ B t := by simp [Has,Finset.insert_subset_iff]
lemma ready_one {t i : ℕ} : Ready {i} t ↔ Free t i := by simp [Ready]
lemma ready_two {t i j : ℕ} : Ready {i,j} t ↔ Free t i ∧ Free t j := by simp [Ready]

lemma low_one {b t i : ℕ} (h : Clean {i} b t) (j) (hj : j ∈ B t) (hl : j < b) :
    j = i := mem_singleton.mp (h.2 j hj hl)
lemma low_two {b t i k : ℕ} (h : Clean {i,k} b t) (j) (hj : j ∈ B t) (hl : j < b) :
    j = i ∨ j = k := by simpa using h.2 j hj hl

lemma near_pair {j : ℕ} (h : Rare (Has {j+1})) : Rare (Has {j,j+2}) := by
  apply from_clean (b:=j+4)
  apply Rare.back
  apply (ready_rare h).shift.shift.mono
  intro t ht
  obtain ⟨hx,hy⟩ := has_two.mp ht.1
  apply ready_one.mpr
  apply free₂
  · intro i hi
    by_cases hl : i < j+4
    · have := low_two ht i hi hl; omega
    · omega
  · intro i hi
    have := jump hi hx
    have := jump hi hy
    omega

lemma propagate {j : ℕ} (h : Rare (Has {j})) : Rare (Has {j+3}) := by
  have h13 : Rare (Has {j+1,j+3}) := by
    apply from_clean (b:=j+7)
    apply Rare.back
    apply (ready_rare h).shift.shift.mono
    intro t ht
    obtain ⟨hx,hy⟩ := has_two.mp ht.1
    apply ready_one.mpr
    apply free₂
    · intro i hi
      by_cases hl : i < j+7
      · have := low_two ht i hi hl; omega
      · omega
    · intro i hi
      have := jump hi hx
      have := jump hi hy
      omega
  have h24 : Rare (Has {j+2,j+4}) := by
    apply from_clean (b:=j+7)
    apply Rare.back
    apply (ready_rare h13).shift.shift.mono
    intro t ht
    obtain ⟨hx,hy⟩ := has_two.mp ht.1
    apply ready_two.mpr
    constructor <;> apply free₂
    all_goals
      intro i hi
    case h | h =>
      by_cases hl : i < j+7
      · have := low_two ht i hi hl; omega
      · omega
    all_goals
      have h₁ := jump hi hx
      have h₂ := jump hi hy
      omega
  apply from_clean (b:=j+7)
  apply Rare.back
  have r := (ready_rare h).shift.shift
  apply (r.either ((ready_rare h24).shift.shift.either r.shift)).mono
  intro t ht
  have hx := has_one.mp ht.1
  by_cases hm : ∃ i ∈ B t, i+1 = j
  · obtain ⟨l,hl,el⟩ := hm
    right
    by_cases hp : j+3 ∈ B t
    · right
      apply ready_one.mpr
      apply free₂ (t:=t+1)
      · intro i hi
        have := jump₂ hl hi
        have := jump₂ hp hi
        omega
      · intro i hi
        by_cases hi' : i < j+7
        · have := low_one ht i hi hi'; omega
        · omega
    · left
      apply ready_two.mpr
      constructor <;> apply free₂
      all_goals
        intro i hi
      case h | h =>
        by_cases hi' : i < j+7
        · have := low_one ht i hi hi'; omega
        · omega
      all_goals
        have hu := jump hi hx
        have hv : i ≠ j+3 := fun e => hp (e ▸ hi)
        omega
  · left
    apply ready_one.mpr
    apply free₂
    · intro i hi
      by_cases hi' : i < j+7
      · have := low_one ht i hi hi'; omega
      · omega
    · intro i hi
      have hu := jump hi hx
      exact ⟨fun he => hm ⟨i,hi,he⟩,by omega⟩
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- Positions k+1,k+2,k+4,k+5,k+7,k+8 in order.
def col (k i : ℕ) := k + 1 + i + i / 2
def proj (k : ℕ) (s : Finset ℕ) := code ((range 6).filter (fun i => col k i ∈ s))
noncomputable def mask (k t : ℕ) := proj k (B t)
lemma proj_lt (k : ℕ) (s : Finset ℕ) : proj k s < 64 :=
  bit_lt (j:=6) (filter_subset _ _)
lemma proj_bit (k i : ℕ) (s : Finset ℕ) :
    (proj k s).testBit i ↔ i < 6 ∧ col k i ∈ s := by
  rw [← mem_bits,proj,bits_code,mem_filter,mem_range]

open Classical in
noncomputable def cut (k y : ℕ) (s : Finset ℕ) :=
  s.filter (fun j => ∀ i : ℕ, i < 6 → col k i = j → y.testBit i)

lemma cut_proj {k x y : ℕ} {s : Finset ℕ} (hs : proj k s = x)
    (hx : y &&& x = y) : proj k (cut k y s) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [proj_bit,cut,mem_filter]
  constructor
  · exact fun h => h.2.2 i h.1 rfl
  · intro hy
    have he : (proj k s).testBit i := by
      have hu := congrArg (fun z : ℕ => z.testBit i) hx
      simp only [Nat.testBit_and,hy,Bool.true_and] at hu
      exact hs.symm ▸ hu
    obtain ⟨hl,hi⟩ := (proj_bit _ _ _).mp he
    refine ⟨hl,hi,?_⟩
    intro j _ hj
    have hij : j = i := by unfold col at hj; omega
    exact hij.symm ▸ hy

lemma cut_inj {k y : ℕ} {s r : Finset ℕ} (he : proj k s = proj k r)
    (hc : cut k y s = cut k y r) : s = r := by
  ext j
  by_cases hj : ∃ i < 6, col k i = j
  · obtain ⟨i,hi,rfl⟩ := hj
    have hh := congrArg (fun z : ℕ => z.testBit i) he
    exact (by simpa only [proj_bit,hi,true_and] using (iff_of_eq (congrArg (· = true) hh)))
  · have h : ∀ i < 6, col k i = j → y.testBit i := fun i hi h => False.elim (hj ⟨i,hi,h⟩)
    have hh : j ∈ cut k y s ↔ j ∈ cut k y r := by rw [hc]
    simp [cut] at hh
    exact hh h

noncomputable def rows (k n x : ℕ) := (range n).filter (fun t => mask k t = x)

lemma deletion (k n : ℕ) {x y : ℕ} (h : y &&& x = y) :
    (rows k n x).card ≤ (rows k n y).card := by
  let f := fun t => cut k y (B t)
  have hs : (rows k n x).image f ⊆ (rows k n y).image B := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨hl,he⟩ := mem_filter.mp ht
    obtain ⟨u,hu,hu'⟩ := submask (t:=t) (s:=f t) (filter_subset _ _)
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr (hu.trans_lt (mem_range.mp hl)),?_⟩,hu'⟩
    rw [mask,hu']
    exact cut_proj he h
  have hi : Set.InjOn f (rows k n x) := by
    intro t ht u hu he
    exact B_injective (cut_inj (((mem_filter.mp ht).2).trans (mem_filter.mp hu).2.symm) he)
  have hh := card_le_card hs
  rw [card_image_of_injOn hi,card_image_of_injective _ B_injective] at hh
  exact hh
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

def good (x : ℕ) : Bool :=
  !(x.testBit 1 && x.testBit 2) && !(x.testBit 3 && x.testBit 4)
def separate (x y i j : ℕ) : Bool :=
  !(x.testBit i && y.testBit j) && !(x.testBit j && y.testBit i)
def block (x y i : ℕ) : Bool :=
  x.testBit (i+1) || x.testBit (i+2) || y.testBit i || y.testBit (i+3)
def edge (x y : ℕ) : Bool :=
  separate x y 1 2 && separate x y 3 4 &&
  block x y 0 && block y x 0 && block x y 2 && block y x 2
def far (x z : ℕ) : Bool :=
  separate x z 0 1 && separate x z 2 3 && separate x z 4 5
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- Tables of 9-bit unsigned integers in increasing order from the low end.
-- The potential is indexed by 64*x+y. The weight has a bias of 130.
def potentialData : ℕ :=
  0x8040000008040000000000000000000000008040000008040000000000000000000000008040000008040000000000000000000000008442000008442000000000000000000000008040000000000000000000000000000000008040000000000000000000000000000000008040000000000000000000000000000000008442000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000002100000000000000000000000000000000002100000000000000000000000000000000004200000000000000000000000000008000000008000000000000000000000000008200000008200000000000000000000000008000000008000000000000000000000000008400000008400000000000000000000000008000000000000000000000000000000000008200000000000000000000000000000000008000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040000008040000008040000008442000000000000000000000000000000000000000008040000008040000008040000008442000000000000000000000000000000000000000008040000008040000008040000008040000000000000000000000000000000000000000008040000008040000008040000008040000000000000000000000000000000000000000000000201008042000000000201008042000000000000000000000000000000000000000000000201008042000000000201008042000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a401e8f47a40000007a001f8007e00000000000000000000000000000000000000000007a401e8f47a40000007a001f8007e00000000000000000000000000000000000000000007a401f0f87c40000007a001f0007c00000000000000000000000000000000000000000007a401f0f87c40000007a001f0007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a3d000007e3f000007a3d000007a3d000007a3d000007e3f000000000000000000000007a3d000000000000008040000000000000008040000000000000000000000000000000007c3e000000000000000000000000000000007c3e000000000000000000000000000000007c3e0000000000000000000000000000000080400000000000000000000000000000000000000000000000000000002010082420000000002010082420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078001f0007c00000007c3f1e0f07c3f000007c001f0008000000000000000000000000007800000000000000007e3f000000000000007e000000000000000000000000000000000078001f0000000000000040000000000000007a001f0000000000000000000000000000007800000000000000000040000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c3e000000000000000000000000000000007c3e000000000000000000000000000000007c3e0000000000000000000000000000000080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100804040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400000080400000080400000080400000000000000000000000000000000000000000080400000080400000080400000080400000000000000000000000000000000000000000080400000080400000080400000080400000000000000000000000000000000000000000080400000080400000080400000080400000000000000000000000000000000000000000000002010080420000000000000000000000000000000000000000000000000000000000000002010080420000000000000000000000000000000000000000000000000000000000000001f0f87c400000000000000000000000000000000000000000000000000000000000000001f0f87c400000000000000000000000000000000000000000000000000000000000000001f0f87c400000000000000000000000000000000000000000000000000000000000000001f0f87c400000000000000000000000000000000000000000000000000000000000000001f0f87c400000000000000000000000000000000000000000000000000000000000000001f0f87c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c3e000007c3e000007a3d000007a3d000007c3e000007c3e000000000000000000000007c3e000000000000008040000000000000008040000000000000000000000000000000007c3e000000000000000000000000000000007c3e000000000000000000000000000000007c3e0000000000000000000000000000000080400000000000000000000000000000000000000000000000000000002010082420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0007c000000000001e0f07a3e000000000000000000000000000000000000000000000000000000000008040000000000000000000000000000000000000000000000000000000400000000000000000001000000000000000000000000000000000000000000000008000000000000000000040000000000000000000000000000
def weightData : ℕ :=
  0x412090482412090482412090482820010482412090484413110a86412090a84412110c86412090482412090482412098884412110844412090884412110886412090c86411110c44
def pot (x y : ℕ) : ℕ := (potentialData >>> (9 * (64*x+y))) % 512
def wt (x : ℕ) : ℕ := (weightData >>> (9*x)) % 512
def masks := (List.range 64).filter good
def verifyAt (x : ℕ) : Bool :=
  masks.all (fun y => !edge x y || masks.all (fun z =>
    !edge y z || !far x z || decide (pot x y + 132 ≤ wt y + pot y z)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma certified : masks.all verifyAt = true := by decide +kernel

lemma in_masks {x : ℕ} (hx : x < 64) (gx : good x) : x ∈ masks :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hx,gx⟩

lemma bound {x y z : ℕ} (hx : x ∈ masks) (hy : y ∈ masks) (hz : z ∈ masks)
    (ex : edge x y) (ey : edge y z) (ez : far x z) :
    pot x y + 132 ≤ wt y + pot y z := by
  have h := List.all_eq_true.mp certified x hx
  unfold verifyAt at h
  have h' := List.all_eq_true.mp h y hy
  simp only [ex,Bool.not_true,Bool.false_or] at h'
  have h'' := List.all_eq_true.mp h' z hz
  simpa [ey,ez] using h''
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- Each triple gives a source mask, a submask, and a positive coefficient.
def moves : List (ℕ × ℕ × ℕ) :=
  [(1,0,25),(4,0,4),(5,1,14),(8,0,27),(9,8,7),(10,8,8),
   (10,2,60),(12,8,2),(13,9,2),(17,16,58),(18,16,2),(20,16,2),
   (21,17,56),(21,5,10),(32,0,6),(33,1,7),(34,2,2),(36,32,2),
   (37,33,3),(40,8,6),(41,9,3),(42,10,66),(44,40,2),(51,50,130)]
def delta (x b : ℕ) : ℤ := if b = x then 1 else 0
def score : List (ℕ × ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (x,y,v)::L, b => (v:ℤ) * (delta x b - delta y b) + score L b

lemma valid_moves : moves.all (fun p => decide (p.2.1 &&& p.1 = p.2.1)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma weight_table : (List.range 64).all (fun b =>
    decide (score moves b = (wt b : ℤ) - 130)) = true := by decide +kernel

lemma delta_sum (k n x : ℕ) :
    ∑ t ∈ range n, delta x (mask k t) = ((rows k n x).card : ℤ) := by
  simp [delta,rows]

lemma score_sum (k n : ℕ) (L : List (ℕ × ℕ × ℕ))
    (h : L.all (fun p => decide (p.2.1 &&& p.1 = p.2.1)) = true) :
    ∑ t ∈ range n, score L (mask k t) ≤ 0 := by
  induction L with
  | nil => simp [score]
  | cons p L ih =>
    obtain ⟨x,y,v⟩ := p
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [score,sum_add_distrib,← mul_sum,sum_sub_distrib,delta_sum]
    have hd : ((rows k n x).card : ℤ) ≤ ((rows k n y).card : ℤ) := by
      exact_mod_cast deletion k n h.1
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd)) (ih h.2)

noncomputable def W (k t : ℕ) : ℤ := (wt (mask k t) : ℤ) - 130
noncomputable def H (k t : ℕ) : ℤ := (pot (mask k t) (mask k (t+1)) : ℤ)
lemma H_bounds (k t : ℕ) : 0 ≤ H k t ∧ H k t < 512 := by
  unfold H pot
  exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by decide : 0 < 512)⟩

lemma W_sum (k n : ℕ) : ∑ t ∈ range n, W k (t+1) ≤ 130 := by
  have h := score_sum k (n+1) moves valid_moves
  have he : (fun t => score moves (mask k t)) = W k := by
    funext t
    exact of_decide_eq_true (List.all_eq_true.mp weight_table _ (List.mem_range.mpr (proj_lt k (B t))))
  rw [he,sum_range_succ'] at h
  have hh : -130 ≤ W k 0 := by unfold W; omega
  omega
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- An exceptional time for the center b+3.
def Bad (b t : ℕ) : Prop :=
  Has {b+2,b+4} t ∨ Ready {b+3} (t+2) ∨ Ready {b+2,b+4} (t+2) ∨
  Has {b} (t+1) ∨ Has {b+6} (t+1) ∨ Has {b+3} t

lemma bad_rare {b : ℕ} (h : Rare (Has {b})) : Rare (Bad b) := by
  have h3 := propagate h
  have hn := near_pair (j:=b+2) h3
  exact hn.either ((ready_rare h3).shift.shift.either ((ready_rare hn).shift.shift.either
    (h.shift.either ((propagate h3).shift.either h3))))

lemma center {b t : ℕ} (h : ¬ Bad b t) :
    (b+2 ∈ B t ∨ b+4 ∈ B t ∨ b+1 ∈ B (t+1) ∨ b+5 ∈ B (t+1)) ∧
    (b+2 ∈ B (t+1) ∨ b+4 ∈ B (t+1) ∨ b+1 ∈ B t ∨ b+5 ∈ B t) := by
  simp only [Bad,has_one,ready_one,ready_two,not_or] at h
  obtain ⟨_,hc,hn,hl,hr,hc'⟩ := h
  constructor
  · by_contra he
    simp only [not_or] at he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he
    apply hc
    apply free₂
    · intro i hi
      have h5 : i ≠ b+1 := fun e => h₃ (e ▸ hi)
      have h6 : i ≠ b+5 := fun e => h₄ (e ▸ hi)
      omega
    · intro i hi
      have h5 : i ≠ b+2 := fun e => h₁ (e ▸ hi)
      have h6 : i ≠ b+4 := fun e => h₂ (e ▸ hi)
      omega
  · by_contra he
    simp only [not_or] at he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he
    apply hn
    constructor <;> apply free₂
    case h | h =>
      intro i hi
      have h5 : i ≠ b+2 := fun e => h₁ (e ▸ hi)
      have h6 : i ≠ b+4 := fun e => h₂ (e ▸ hi)
      have h7 : i ≠ b := fun e => hl (e ▸ hi)
      have h8 : i ≠ b+6 := fun e => hr (e ▸ hi)
      omega
    all_goals
      intro i hi
      have h5 : i ≠ b+1 := fun e => h₃ (e ▸ hi)
      have h6 : i ≠ b+5 := fun e => h₄ (e ▸ hi)
      have h7 : i ≠ b+3 := fun e => hc' (e ▸ hi)
      omega

lemma mask_bit {k i t : ℕ} (hi : i < 6) :
    (mask k t).testBit i ↔ col k i ∈ B t := by
  simp only [mask,proj_bit,hi,true_and]

lemma sep_of {k t u i j : ℕ}
    (h : ∀ a ∈ B t, ∀ b ∈ B u, a+i ≠ b ∧ b+i ≠ a)
    (he : col k j + i = col k (j+1)) :
    separate (mask k t) (mask k u) j (j+1) := by
  simp only [separate,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    mask,proj_bit]
  exact ⟨fun ⟨ha,hb⟩ => (h _ ha.2 _ hb.2).1 he, fun ⟨ha,hb⟩ => (h _ ha.2 _ hb.2).2 he⟩

lemma far_mask (k t : ℕ) : far (mask k t) (mask k (t+2)) := by
  simp only [far,Bool.and_eq_true]
  have h := fun a (ha : a ∈ B t) b (hb : b ∈ B (t+2)) => jump₂ ha hb
  exact ⟨⟨sep_of h (by rfl),sep_of h (by rfl)⟩,sep_of h (by rfl)⟩

end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

def Exc (k t : ℕ) : Prop := Bad k t ∨ Bad (k+3) t
def Skip (k t : ℕ) : Prop := Exc k t ∨ Exc k (t+1) ∨ Exc k (t+2)
lemma skip_rare {k : ℕ} (h : Rare (Has {k})) : Rare (Skip k) := by
  have r : Rare (Exc k) := (bad_rare h).either (bad_rare (propagate h))
  exact r.either (r.shift.either r.shift.shift)

lemma legal {k t : ℕ} (h : ¬ Exc k t) : mask k t ∈ masks := by
  apply in_masks (proj_lt _ _)
  simp only [Exc,Bad,has_two,not_or] at h
  simp only [good,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  exact ⟨fun ⟨ha,hb⟩ => h.1.1 ⟨(mask_bit (by decide : 1 < 6)).mp ha,
      (mask_bit (by decide : 2 < 6)).mp hb⟩,
    fun ⟨ha,hb⟩ => h.2.1 ⟨(mask_bit (by decide : 3 < 6)).mp ha,
      (mask_bit (by decide : 4 < 6)).mp hb⟩⟩

lemma linked {k t : ℕ} (h : ¬ Exc k t) : edge (mask k t) (mask k (t+1)) := by
  have h₀ := center (show ¬ Bad k t from fun e => h (Or.inl e))
  have h₃ := center (show ¬ Bad (k+3) t from fun e => h (Or.inr e))
  have hn := fun a (ha : a ∈ B t) b (hb : b ∈ B (t+1)) => jump ha hb
  simp only [edge,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨sep_of hn (by rfl),sep_of hn (by rfl)⟩,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals simp only [block,Bool.or_eq_true,mask,proj_bit,or_assoc]
  all_goals simp only [Nat.reduceAdd,Nat.reduceLT,true_and]
  · exact h₀.1
  · exact h₀.2
  · exact h₃.1
  · exact h₃.2

lemma local_bound {k t : ℕ} (h : ¬ Skip k t) :
    2 ≤ W k (t+1) + (H k (t+1) - H k t) := by
  simp only [Skip,not_or] at h
  obtain ⟨ha,hb,hc⟩ := h
  have hh := bound (legal ha) (legal hb) (legal hc) (linked ha) (linked hb) (far_mask k t)
  unfold W H
  rw [show t+1+1 = t+2 from rfl]
  omega
end Knight

namespace Knight
open Finset OMA.S_oeis_a396188

-- Sum the certified local inequalities. Charge 650 per exceptional time,
-- even allowing for a full drop in the potential.
lemma global_bound (k m : ℕ) :
    2^m ≤ 650 * (hits (Skip k) m).card + 642 := by
  classical
  let n : ℕ := 2^m
  have hi : ∀ t ∈ range n, (2 : ℤ) ≤ W k (t+1) +
      (H k (t+1) - H k t) + (if Skip k t then 650 else 0) := by
    intro t _
    by_cases he : Skip k t
    · rw [if_pos he]
      have h₁ := H_bounds k t
      have h₂ := H_bounds k (t+1)
      unfold W
      omega
    · rw [if_neg he,add_zero]
      exact local_bound he
  have hs := sum_le_sum hi
  have hcost : ∑ t ∈ range n, (if Skip k t then (650:ℤ) else 0) =
      ((hits (Skip k) m).card : ℤ) * 650 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
      sum_range_sub,hcost] at hs
  have hw := W_sum k n
  have hu := H_bounds k n
  have hv := H_bounds k 0
  change n ≤ _
  omega

lemma all_powers (k : ℕ) : ∃ t, a t = 2^k := by
  by_contra h
  have hr : Rare (Has {k}) := by
    apply Poly.mono (Poly.const 0)
    intro m
    apply le_of_eq
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun t ht => by
      obtain ⟨u,_,hu⟩ := submask (t:=t) (s:={k}) (mem_hits.mp ht).2
      apply h
      refine ⟨u,bits_injective ?_⟩
      change B u = bits (2^k)
      rw [hu]
      simp [bits]
  exact notPoly (Poly.mono (((Poly.const 650).mul (skip_rare hr)).add (Poly.const 642))
    (global_bound k))

end Knight

theorem OMA.solution : type_of% @OMA.S_oeis_a396188.main := by
  exact Knight.all_powers
