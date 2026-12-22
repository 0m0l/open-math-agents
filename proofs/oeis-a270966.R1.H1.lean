import OMAReductions.R_oeis_a270966_R1

/-!
# Single and multiple representations in A270966 through 1000
Credit: @Oceanswave

Each admissible pair of square terms contributes one translated set of
generalized pentagonal numbers. While adding the translates, keep the union
and the set of indices hit by two distinct pairs. Two kernel computations
certify the first 1000 positive indices, with three exceptions to multiplicity.
-/

namespace PentagonalSquares
open OMA.S_oeis_a270966

def pent (z : ℤ) := z * (3*z+1) / 2

lemma pent_bounds (z : ℤ) : 0 ≤ pent z ∧ z ≤ pent z ∧ -z ≤ pent z := by
  have h₁ : 0≤z*(z+1) := by
    rcases le_or_gt 0 z with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have h₂ : 0≤z*(z-1) := by
    rcases le_or_gt z 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hs : z^2 ≤ pent z := by
    apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<2)).mpr
    nlinarith
  exact ⟨(sq_nonneg _).trans hs,by nlinarith,by nlinarith⟩

lemma finite_reps (n : ℕ) : {t : ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_Icc (-(n:ℤ)) (n:ℤ)))).subset
  rintro ⟨x,y,z⟩ ⟨hxy,he,_⟩
  change (x:ℤ)^2+(y:ℤ)^2+pent z=n at he
  obtain ⟨hz,hp,hm⟩ := pent_bounds z
  have hy : (y:ℤ) ≤ n := by
    nlinarith [sq_nonneg (x:ℤ),sq_nonneg ((y:ℤ)-1),show 0≤(x:ℤ) by positivity]
  exact ⟨hxy.trans (by exact_mod_cast hy),by exact_mod_cast hy,
    ⟨by nlinarith [sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)],by nlinarith [sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]⟩⟩

def signed : List ℤ := (List.range 53).map (fun n => (n:ℤ)-26)
def pentBits : List ℤ → ℕ
  | [] => 0
  | z::zs => (1 <<< (pent z).toNat) ||| pentBits zs

lemma pent_witness (zs : List ℤ) (k : ℕ) (h : (pentBits zs).testBit k = true) :
    ∃ z : ℤ, (k:ℤ) = pent z := by
  induction zs with
  | nil => simp [pentBits] at h
  | cons z zs ih =>
    simp only [pentBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨hle,he⟩|hh
    · have eq : k = (pent z).toNat := by omega
      exact ⟨z,eq ▸ Int.toNat_of_nonneg (pent_bounds z).1⟩
    · exact ih hh

def pairs := (List.range 32).flatMap fun x =>
  ((List.range 32).filter fun y => decide (x ≤ y ∧ ((x+1).Prime ∨ (y+1).Prime))).map (x,·)

def label (q : ℕ × ℕ) := pentBits signed <<< (q.1^2+q.2^2)

lemma translate {q : ℕ × ℕ} {n : ℕ} (hq : q ∈ pairs) (hn : (label q).testBit n = true) :
    ∃ z : ℤ, P n q.1 q.2 z := by
  obtain ⟨x,_,y,hy,eq⟩ : ∃ x ∈ List.range 32, ∃ y,
      y ∈ (List.range 32).filter (fun y => decide (x≤y ∧ ((x+1).Prime ∨ (y+1).Prime))) ∧
        (x,y)=q := by simpa [pairs] using hq
  obtain rfl := eq
  have good := of_decide_eq_true (List.mem_filter.mp hy).2
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hn
  obtain ⟨z,hz⟩ := pent_witness _ _ hn.2
  refine ⟨z,good.1,?_,good.2⟩
  change (x:ℤ)^2+(y:ℤ)^2+pent z=n
  rw [← hz, Nat.cast_sub hn.1]
  push_cast
  ring

def hits {α : Type*} (bits : α → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let rest := hits bits xs
    (bits x ||| rest.1, (bits x &&& rest.1) ||| rest.2)

lemma single {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ)
    (h : (hits bits xs).1.testBit n = true) : ∃ x ∈ xs, (bits x).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    simp only [hits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|ht
    · exact ⟨x,List.mem_cons_self,hx⟩
    · obtain ⟨y,hy,hb⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩

lemma double_hit {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ) (hd : xs.Nodup)
    (h : (hits bits xs).2.testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (bits x).testBit n = true ∧ (bits y).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp hd
    simp only [hits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨hx,ht⟩|h₂
    · obtain ⟨y,hy,hb⟩ := single bits xs n ht
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun eq => fresh (eq ▸ hy),hx,hb⟩
    · obtain ⟨y,hy,z,hz,ne,by',bz⟩ := ih distinct h₂
      exact ⟨y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,ne,by',bz⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma certificate : pairs.Nodup ∧
    ((hits label pairs).1 ||| 1) % (1 <<< 1001) = (1 <<< 1001)-1 ∧
    ((hits label pairs).2 ||| 1 ||| (1 <<< 1) ||| (1 <<< 49) ||| (1 <<< 608)) %
      (1 <<< 1001) = (1 <<< 1001)-1 := by decide +kernel

lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v

end PentagonalSquares

theorem OMA.solution : OMA.R_oeis_a270966_R1.H1 := by
  intro n hn hu
  have le : n < 1001 := by omega
  obtain ⟨hd,c₁,c₂⟩ := PentagonalSquares.certificate
  have h₁ := PentagonalSquares.extract le c₁
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero,hn.ne'] at h₁
  obtain ⟨q,hq,hb⟩ := PentagonalSquares.single _ _ n h₁
  obtain ⟨z,hz⟩ := PentagonalSquares.translate hq hb
  refine ⟨(Set.ncard_pos (PentagonalSquares.finite_reps n)).mpr ⟨(q.1,q.2,z),hz⟩,?_⟩
  intro one
  by_contra h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  have h₂ := PentagonalSquares.extract le c₂
  have off (k : ℕ) (hk : n ≠ k) : (1 <<< k : ℕ).testBit n = false := by
    rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.testBit_two_pow_of_ne hk.symm
  have zeroOff : Nat.testBit 1 n = false :=
    Bool.eq_false_iff.mpr (fun h => hn.ne' (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
  have two : (PentagonalSquares.hits PentagonalSquares.label PentagonalSquares.pairs).2.testBit n =
      true := by
    simpa only [Nat.testBit_or,zeroOff,off 1 (fun e => h (Or.inl e)),off 49 (fun e => h (Or.inr (Or.inl e))),
      off 608 (fun e => h (Or.inr (Or.inr e))),Bool.or_false] using h₂
  obtain ⟨x,hx,y,hy,hne,bx,by'⟩ := PentagonalSquares.double_hit _ _ n hd two
  obtain ⟨zx,hxz⟩ := PentagonalSquares.translate hx bx
  obtain ⟨zy,hyz⟩ := PentagonalSquares.translate hy by'
  have bound := (Set.one_lt_ncard (PentagonalSquares.finite_reps n)).mpr
    (show ∃ a ∈ _, ∃ b ∈ _, a ≠ b from
      ⟨(x.1,x.2,zx),hxz,(y.1,y.2,zy),hyz,fun eq => hne (congrArg (fun t : ℕ × ℕ × ℤ => (t.1,t.2.1)) eq)⟩)
  exact (Nat.ne_of_gt bound) one
