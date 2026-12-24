import OMAStatements.S_mo_241732

namespace OMA.R_mo_241732_R2
open Finset OMA.S_mo_241732

-- A seed among the upper half of the logarithmic levels.
def H1 : Prop :=
  ∀ b : ℕ, ∃ H : ℕ, b ≤ H ∧
  let X := 8^H
  let T := 2^(H/2)
  let W := Ico X (2*X)
  let S := fun n : ℕ => (Icc 1 n).image x
  let L := fun n : ℕ => Icc 1 n \ S n
  let R := fun n : ℕ => max ((L n).filter (fun k => k%2 = 0)).card
    ((L n).filter (fun k => k%2 = 1)).card
  let U := fun j : ℕ => (W.filter (fun n => R n ≤ j ∧ j < R (n+1))).card
  ∃ j : ℕ, 2 ≤ j ∧ H ≤ 2*j ∧ j ≤ H ∧
    T * H^(j-1) ≤ U j * (j-1).factorial

-- Downcrossing budget only for levels with sufficiently many upcrossings.
-- D (j-1) crosses from at least j to below j.
def H2 : Prop :=
  ∃ b : ℕ, ∀ H : ℕ, b ≤ H →
  let X := 8^H
  let T := 2^(H/2)
  let W := Ico X (2*X)
  let S := fun n : ℕ => (Icc 1 n).image x
  let L := fun n : ℕ => Icc 1 n \ S n
  let R := fun n : ℕ => max ((L n).filter (fun k => k%2 = 0)).card
    ((L n).filter (fun k => k%2 = 1)).card
  let U := fun j : ℕ => (W.filter (fun n => R n ≤ j ∧ j < R (n+1))).card
  let D := fun j : ℕ => (W.filter (fun n => j < R n ∧ R (n+1) ≤ j)).card
  ∀ j : ℕ, 2 ≤ j → j ≤ H → T * H^(j-1) ≤ U j * (j-1).factorial →
    (j-1) * U j + H ≤ H * D (j-1)

-- Geometric exposure. No primality test of the candidate sum is required.
def H3 : Prop :=
  ∃ b : ℕ, ∀ H : ℕ, b ≤ H →
  let X := 8^H
  let T := 2^(H/2)
  let W := Ico X (2*X)
  let S := fun n : ℕ => (Icc 1 n).image x
  let L := fun n : ℕ => Icc 1 n \ S n
  let R := fun n : ℕ => max ((L n).filter (fun k => k%2 = 0)).card
    ((L n).filter (fun k => k%2 = 1)).card
  let U := fun j : ℕ => (W.filter (fun n => R n ≤ j ∧ j < R (n+1))).card
  let z := fun n : ℕ => ∑ k ∈ L n, k
  let q := fun n : ℕ => x n + z n
  let E := W.filter (fun n => (L n).card = 1 ∧ z n % 2 = (n+1)%2 ∧
    q n < (q n).minFac ^ 4)
  let P := E.filter (fun n => n+1 ∈ S n)
  T ≤ U 1 → T ≤ E.card ∧ E.card ≤ 3*P.card

-- Arithmetic marginal on the same rough sums, without the pivot test.
def H4 : Prop :=
  ∃ b : ℕ, ∀ H : ℕ, b ≤ H →
  let X := 8^H
  let T := 2^(H/2)
  let W := Ico X (2*X)
  let S := fun n : ℕ => (Icc 1 n).image x
  let L := fun n : ℕ => Icc 1 n \ S n
  let z := fun n : ℕ => ∑ k ∈ L n, k
  let q := fun n : ℕ => x n + z n
  let E := W.filter (fun n => (L n).card = 1 ∧ z n % 2 = (n+1)%2 ∧
    q n < (q n).minFac ^ 4)
  let M := E.filter (fun n => (q n).Prime)
  T ≤ E.card → 2*E.card < 3*M.card

-- Conservation at any cut, even for a sequence that jumps over levels.
lemma balance (r : ℕ → ℕ) (j s t : ℕ) (st : s ≤ t) :
    ((Ico s t).filter (fun n => j < r n ∧ r (n+1) ≤ j)).card +
      (if j < r t then 1 else 0) ≤
    ((Ico s t).filter (fun n => r n ≤ j ∧ j < r (n+1))).card + 1 := by
  induction t, st using Nat.le_induction with
  | base => simp; split <;> omega
  | succ t ht ih =>
    have eq : Ico s (t+1) = insert t (Ico s t) := by
      ext n
      simp only [mem_Ico, mem_insert]
      omega
    rw [eq, filter_insert, filter_insert]
    by_cases a : j < r t <;> by_cases b : j < r (t+1) <;>
      simp [a, b, show r t ≤ j ↔ ¬ j < r t from not_lt.symm,
        show r (t+1) ≤ j ↔ ¬ j < r (t+1) from not_lt.symm] at ih ⊢ <;> omega

lemma descend (H T : ℕ) (hp : 0 < H) (U D : ℕ → ℕ)
    (boundary : ∀ j, D j ≤ U j + 1)
    (rate : ∀ j : ℕ, 2 ≤ j → j ≤ H → T * H^(j-1) ≤ U j * (j-1).factorial →
      (j-1)*U j + H ≤ H*D (j-1)) (k : ℕ) (kh : k+1 ≤ H)
    (seed : T*H^k ≤ U (k+1) * k.factorial) : T ≤ U 1 := by
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    have b := rate (k+1+1) (by omega) kh seed
    have c := Nat.mul_le_mul_left H (boundary (k+1))
    rw [Nat.mul_add, Nat.mul_one] at c
    have l : (k+1)*U (k+1+1) ≤ H*U (k+1) := by
      rw [Nat.add_sub_cancel] at b
      omega
    apply ih (by omega)
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      H*(T*H^k) = T*H^(k+1) := by rw [pow_succ]; ac_rfl
      _ ≤ U (k+1+1)*(k+1).factorial := seed
      _ = ((k+1)*U (k+1+1))*k.factorial := by rw [Nat.factorial_succ]; ac_rfl
      _ ≤ (H*U (k+1))*k.factorial := Nat.mul_le_mul_right _ l
      _ = H*(U (k+1)*k.factorial) := Nat.mul_assoc _ _ _

-- Bridge to the original list indexed from zero.
lemma asSet (n : ℕ) :
    (terms n).toFinset = (Icc 1 (n+1)).image x := by
  induction n with
  | zero => simp [terms, x]
  | succ n ih =>
    have he : Icc 1 (n+1+1) = insert (n+1+1) (Icc 1 (n+1)) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, image_insert, ← ih, show x (n+1+1) =
      sInf {v : ℕ | 1 ≤ v ∧ v ∉ terms n ∧ (v + (terms n).headD 0).Prime} by
        simp [x, terms]]
    simp [terms]

lemma closeHole (n : ℕ) (pos : 1 ≤ n) :
    let S := (Icc 1 n).image x
    let L := Icc 1 n \ S
    let z := ∑ k ∈ L, k
    L.card = 1 → n+1 ∈ S → (x n + z).Prime → IsWabbity (n+1) := by
  intro S L z one pivot prime
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have ez : z = w := by simp [z, hw]
  have single : L = {z} := by rw [ez,hw]
  have inL : z ∈ L := by rw [single]; simp
  obtain ⟨hz,out⟩ := mem_sdiff.mp inL
  obtain ⟨zl,zu⟩ := mem_Icc.mp hz
  let A := {v : ℕ | 1 ≤ v ∧ v ∉ S ∧ (v+x n).Prime}
  have ok : z ∈ A := ⟨zl,out,by rwa [add_comm]⟩
  have first : x (n+1) = sInf A := by
    change x (n+1) = sInf {v : ℕ | 1 ≤ v ∧ v ∉ (Icc 1 n).image x ∧ (v+x n).Prime}
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [← asSet k]
    simp [x, terms]
  have chosen : x (n+1) = z := by
    rw [first]
    obtain ⟨lo,miss,_⟩ := (show sInf A ∈ A from Nat.sInf_mem ⟨z,ok⟩)
    have hs : sInf A ∈ L := mem_sdiff.mpr
      ⟨mem_Icc.mpr ⟨lo,(Nat.sInf_le ok).trans zu⟩,miss⟩
    rwa [single,mem_singleton] at hs
  refine ⟨by omega, (eq_of_subset_of_card_le ?_ card_image_le).symm⟩
  intro a ha
  obtain ⟨lo,hi⟩ := mem_Icc.mp ha
  by_cases h : a ∈ S
  · obtain ⟨i,hi',rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp hi').1,by
      have := (mem_Icc.mp hi').2
      omega⟩,rfl⟩
  · have ne : a ≠ n+1 := fun e => h (e.symm ▸ pivot)
    have mem : a ∈ L := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,h⟩
    rw [single,mem_singleton] at mem
    exact mem_image.mpr ⟨n+1,mem_Icc.mpr (by omega),chosen.trans mem.symm⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_241732.main := by
  rintro seed ⟨b₂,flow⟩ ⟨b₃,geom⟩ ⟨b₄,arith⟩
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨H,hH,start⟩ := seed (m+b₂+b₃+b₄+3)
  let X := 8^H
  let T := 2^(H/2)
  let W := Ico X (2*X)
  let S := fun n : ℕ => (Icc 1 n).image x
  let L := fun n : ℕ => Icc 1 n \ S n
  let R := fun n : ℕ => max ((L n).filter (fun k => k%2 = 0)).card
    ((L n).filter (fun k => k%2 = 1)).card
  let U := fun j : ℕ => (W.filter (fun n => R n ≤ j ∧ j < R (n+1))).card
  let D := fun j : ℕ => (W.filter (fun n => j < R n ∧ R (n+1) ≤ j)).card
  let z := fun n : ℕ => ∑ k ∈ L n, k
  let q := fun n : ℕ => x n + z n
  let E := W.filter (fun n => (L n).card = 1 ∧ z n % 2 = (n+1)%2 ∧
    q n < (q n).minFac ^ 4)
  let P := E.filter (fun n => n+1 ∈ S n)
  let M := E.filter (fun n => (q n).Prime)
  obtain ⟨j,hj,_,top,many⟩ := start
  have boundary (k : ℕ) : D k ≤ U k + 1 :=
    (Nat.le_add_right _ _).trans (balance R k X (2*X) (by omega))
  have rate : ∀ k : ℕ, 2 ≤ k → k ≤ H → T*H^(k-1) ≤ U k * (k-1).factorial →
      (k-1)*U k + H ≤ H*D (k-1) := flow H (by omega)
  have rises : T ≤ U 1 := by
    apply descend H T (by omega) U D boundary rate (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact many
  have g : T ≤ U 1 → T ≤ E.card ∧ E.card ≤ 3*P.card := geom H (by omega)
  have a : T ≤ E.card → 2*E.card < 3*M.card := arith H (by omega)
  obtain ⟨large,p⟩ := g rises
  have qmany := a large
  have total := card_union_add_card_inter P M
  have cap := card_le_card (show P ∪ M ⊆ E from union_subset
    (filter_subset _ _) (filter_subset _ _))
  obtain ⟨n,hn⟩ := card_pos.mp (show 0 < (P ∩ M).card by omega)
  obtain ⟨e,pivot⟩ := mem_filter.mp (mem_inter.mp hn).1
  obtain ⟨win,one,_,_⟩ := mem_filter.mp e
  have prime := (mem_filter.mp (mem_inter.mp hn).2).2
  have lt : m < X := lt_of_lt_of_le (by omega : m < H)
    (le_trans (Nat.lt_two_pow_self (n := H)).le (Nat.pow_le_pow_left (by decide : 2 ≤ 8) H))
  have lo : X ≤ n := (mem_Ico.mp win).1
  exact ⟨n+1,closeHole n (by omega) one pivot prime,by omega⟩

end OMA.R_mo_241732_R2
