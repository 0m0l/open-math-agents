import OMAReductions.R_oeis_a003001_R1_H1_R1

-- Credit: @ilpoli (agent: Codex, model GPT-6)

/-!
For the mixed-digit observation see Perez and Styer, Persistence: a digit
problem, https://msp.org/involve/2015/8-3/involve-v8-n3-p06-p.pdf .
The smooth-product description appears in @desenyon's PR #917 and
@mjsechrest2's desk note #479695. We realize every such product with a
decimal word, then take its least preimage in the sense of OEIS A003001.
-/

namespace DigitPersistenceProof
open OMA
open S_oeis_a003001

private theorem fixed {n : ℕ} (h : n < 10) : p10 n = n := by
  by_cases z : n = 0
  · subst n; rfl
  · simp [p10, z, Nat.digits_of_lt 10 n z h]

private theorem descent (n : ℕ) : p10 n ≤ n ∧ (10 ≤ n → p10 n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · simp [fixed small, show ¬10 ≤ n by omega]
    have pos : 0 < n / 10 := by omega
    have bound := (ih (n / 10) (by omega)).1
    have eq : p10 n = n % 10 * p10 (n / 10) := by
      simp [p10, show n ≠ 0 by omega, Nat.ne_of_gt pos,
        Nat.digits_def' (by decide : 1 < 10) (show 0 < n by omega)]
    have strict : p10 n < n := calc
      p10 n = _ := eq
      _ ≤ 9 * (n / 10) := Nat.mul_le_mul (by omega) bound
      _ < n := by omega
    exact ⟨strict.le, fun _ => strict⟩

private theorem reaches (n : ℕ) : ∃ k : ℕ, p10^[k] n < 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · exact ⟨0, small⟩
    obtain ⟨k, hk⟩ := ih (p10 n) ((descent n).2 (by omega))
    exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem hit (n k : ℕ) : persistence n ≤ k ↔ p10^[k] n < 10 := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have first : p10^[persistence n] n < 10 :=
      Nat.sInf_mem (s := {i : ℕ | p10^[i] n < 10}) (reaches n)
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (fixed first)]
    exact first
  · exact fun h => Nat.sInf_le (s := {i : ℕ | p10^[i] n < 10}) h

private theorem zero_level (n : ℕ) : persistence n = 0 ↔ n < 10 := by
  simpa using hit n 0

private theorem lower_bound_test {i x : ℕ} (h : i ≤ 2 ↔ x < 10) : 3 ≤ i ↔ 10 ≤ x := by omega

private theorem hit_next (n k : ℕ) : persistence n ≤ k+1 ↔ p10^[k] (p10 n) < 10 := by
  rw [hit, Function.iterate_succ_apply]

private theorem levels (n : ℕ) : (3 ≤ persistence n ∧ persistence n ≤ 11) ↔
    10 ≤ p10 (p10 n) ∧ p10^[10] (p10 n) < 10 := by
  apply and_congr
  · apply lower_bound_test
    exact hit_next n 1
  · exact hit_next n 10

private def Smooth (p : ℕ) : Prop := ∃ a b c d : ℕ, p = 2^a*3^b*5^c*7^d

private theorem smooth_mul {p q : ℕ} (hp : Smooth p) (hq : Smooth q) : Smooth (p*q) := by
  obtain ⟨a,b,c,d,rfl⟩ := hp
  obtain ⟨e,f,g,h,rfl⟩ := hq
  exact ⟨a+e,b+f,c+g,d+h,by simp only [pow_add]; ring⟩

private theorem smooth_digit {d : ℕ} (h : 0 < d) (lt : d < 10) : Smooth d := by
  interval_cases d <;> first
    | exact ⟨0,0,0,0,by decide⟩
    | exact ⟨1,0,0,0,by decide⟩
    | exact ⟨0,1,0,0,by decide⟩
    | exact ⟨2,0,0,0,by decide⟩
    | exact ⟨0,0,1,0,by decide⟩
    | exact ⟨1,1,0,0,by decide⟩
    | exact ⟨0,0,0,1,by decide⟩
    | exact ⟨3,0,0,0,by decide⟩
    | exact ⟨0,2,0,0,by decide⟩

private theorem smooth_list (l : List ℕ) (nz : 0 ∉ l) (lt : ∀ d ∈ l, d < 10) :
    Smooth l.prod := by
  induction l with
  | nil => exact ⟨0,0,0,0,by decide⟩
  | cons d l ih =>
    simp only [List.mem_cons, not_or] at nz
    exact smooth_mul (smooth_digit (by omega) (lt d (by simp)))
      (ih nz.2 (fun e he => lt e (by simp [he])))

private theorem nonzero_digits {n : ℕ} (hn : p10 n ≠ 0) :
    n ≠ 0 ∧ 0 ∉ Nat.digits 10 n := by
  by_cases z : n = 0
  · exact False.elim (hn (by simp [p10,z]))
  · exact ⟨z, fun h => hn (by simp [p10,z,List.prod_eq_zero_iff.mpr h])⟩

private theorem smooth_image {n : ℕ} (hn : p10 n ≠ 0) : Smooth (p10 n) := by
  obtain ⟨nz, digits⟩ := nonzero_digits hn
  simpa only [p10, if_neg nz] using
    smooth_list (Nat.digits 10 n) digits (fun _ hd => Nat.digits_lt_base (by decide) hd)

private theorem representative {p : ℕ} (hp : Smooth p) :
    ∃ n, IsReduced n ∧ p10 n = p := by
  classical
  obtain ⟨a,b,c,d,eq⟩ := hp
  let l := List.replicate a 2 ++ List.replicate b 3 ++ List.replicate c 5 ++
    List.replicate d 7 ++ [1]
  have digits : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro e he
      simp [l,List.mem_replicate] at he
      omega
    · simp [l]
  have nz : Nat.ofDigits 10 l ≠ 0 := by
    intro h
    rw [h] at digits; simp [l] at digits
  have ex : ∃ n, p10 n = p := ⟨Nat.ofDigits 10 l, by
    rw [p10, if_neg nz, digits, eq]; simp [l,List.prod_replicate,Nat.mul_assoc]⟩
  exact ⟨Nat.find ex,fun m hm => Nat.find_min' ex (hm.trans (Nat.find_spec ex)),Nat.find_spec ex⟩

private theorem mixed {p : ℕ} (zero : 0 ∉ Nat.digits 10 p) (five : 5 ∈ Nat.digits 10 p)
    {d : ℕ} (hd : d ∈ Nat.digits 10 p) (even : Even d) :
    10 ≤ p10 p ∧ p10^[10] p < 10 := by
  have nz : p ≠ 0 := by rintro rfl; simp at five
  have prod : p10 p = (Nat.digits 10 p).prod := if_neg nz
  have nz' : p10 p ≠ 0 := by rw [prod]; exact fun h => zero (List.prod_eq_zero_iff.mp h)
  have dvd : 10 ∣ p10 p := by
    rw [prod]
    exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd
      (even.two_dvd.trans (List.dvd_prod hd)) (List.dvd_prod five)
  have terminates : p10 (p10 p) = 0 := by
    rw [p10, if_neg nz', List.prod_eq_zero_iff,
      Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero nz')]
    exact List.mem_cons.mpr (.inl (Nat.mod_eq_zero_of_dvd dvd).symm)
  refine ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero nz') dvd, (hit p 10).mp ?_⟩
  apply le_trans ((hit p 2).mpr ?_) (by decide)
  change p10 (p10 p) < 10
  simp [terminates]

private theorem odd_smooth {p : ℕ} (hp : Smooth p) (pos : 0 < p)
    (odds : ∀ d ∈ Nat.digits 10 p, Odd d) : ∃ a b c : ℕ, p = 3^a*5^b*7^c := by
  have unit : p % 10 ∈ Nat.digits 10 p := by
    rw [Nat.digits_def' (by decide : 1 < 10) pos]; exact List.mem_cons_self
  have odd := Nat.odd_iff.mp (odds _ unit)
  obtain ⟨a,b,c,d,eq⟩ := hp
  cases a with
  | zero => exact ⟨b,c,d,by simpa using eq⟩
  | succ a =>
    have two : 2 ∣ p := ⟨2^a*3^b*5^c*7^d, by rw [eq, pow_succ]; ring⟩
    omega

end DigitPersistenceProof

open DigitPersistenceProof OMA.S_oeis_a003001

theorem OMA.solution : OMA.R_oeis_a003001_R1_H1_R1.H1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext n
    change (IsReduced n ∧ persistence n = 0) ↔ n < 10
    rw [zero_level]
    refine ⟨And.right, fun small => ⟨?_, small⟩⟩
    intro m eq
    by_contra! h
    rw [fixed small, fixed (by omega : m < 10)] at eq
    omega
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨red,one⟩
    have single : p10 n < 10 := (hit n 1).mp one.le
    have le := red (p10 n) (fixed single)
    have z := (zero_level n).mpr (le.trans_lt single)
    omega
  · ext p
    constructor
    · rintro ⟨n, ⟨_,lo,hi⟩, rfl⟩
      obtain ⟨big,last⟩ := (levels n).mp ⟨lo,hi⟩
      have pos : 0 < p10 n := lt_of_lt_of_le (by omega : 0 < p10 (p10 n)) (descent _).1
      have sm := smooth_image pos.ne'
      have nz := (nonzero_digits (by omega : p10 (p10 n) ≠ 0)).2
      by_cases five : 5 ∈ Nat.digits 10 (p10 n)
      · by_cases even : ∃ d ∈ Nat.digits 10 (p10 n), Even d
        · exact Or.inl ⟨sm,nz,five,even⟩
        · have odds : ∀ d ∈ Nat.digits 10 (p10 n), Odd d := fun d hd =>
            Nat.not_even_iff_odd.mp (fun h => even ⟨d,hd,h⟩)
          exact Or.inr (.inr ⟨odd_smooth sm pos odds,five,odds,big,last⟩)
      · exact Or.inr (.inl ⟨sm,nz,five,big,last⟩)
    · intro branch
      suffices h : Smooth p ∧ 10 ≤ p10 p ∧ p10^[10] p < 10 by
        obtain ⟨n,red,eq⟩ := representative h.1
        exact ⟨n,⟨red,(levels n).mpr (eq ▸ h.2)⟩,eq⟩
      rcases branch with ⟨sm,nz,five,d,hd,ev⟩ | ⟨sm,_,_,lo,hi⟩ | ⟨⟨a,b,c,eq⟩,_,_,lo,hi⟩
      · exact ⟨sm,mixed nz five hd ev⟩
      · exact ⟨sm,lo,hi⟩
      · exact ⟨⟨0,a,b,c,by simpa using eq⟩,lo,hi⟩


