import OMAStatements.S_mo_503448
import Mathlib

-- Problem: mo-503448
-- Upstream: https://mathoverflow.net/questions/503448
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_503448
namespace OMA.Aux_mo_503448

variable {p : ℕ} {x y : ZP} {a b k d B : ℤ} {n : ℕ}

lemma witness (h : PadicValGe p x a) :
    ∃ m : ℕ, a + x.2 ≤ (m : ℤ) ∧ (p : ℤ)^m ∣ x.1 := by
  rcases h with h | ⟨m, hm, hd⟩
  · exact ⟨(a + x.2).toNat, by omega, h ▸ dvd_zero _⟩
  · exact ⟨m, hm, by simpa using hd⟩

lemma plus (h : PadicValGe p x a) (g : PadicValGe p y b) :
    PadicValGe p (zpAdd p x y) (min a b) := by
  obtain ⟨i, hi, u⟩ := witness h
  obtain ⟨j, hj, v⟩ := witness g
  right
  refine ⟨min (i+y.2) (j+x.2), ?_, ?_⟩
  · simp only [zpAdd]
    omega
  · simp only [zpAdd, Nat.cast_pow]
    apply dvd_add
    · apply dvd_trans (pow_dvd_pow (p : ℤ) (min_le_left _ _))
      rw [pow_add]
      exact mul_dvd_mul u (dvd_refl _)
    · apply dvd_trans (pow_dvd_pow (p : ℤ) (min_le_right _ _))
      rw [pow_add]
      exact mul_dvd_mul v (dvd_refl _)

lemma times (h : PadicValGe p x a) (g : PadicValGe p y b) :
    PadicValGe p (zpMul x y) (a+b) := by
  obtain ⟨i, hi, u⟩ := witness h
  obtain ⟨j, hj, v⟩ := witness g
  right
  refine ⟨i+j, ?_, ?_⟩
  · simp only [zpMul]
    omega
  · simpa only [zpMul, Nat.cast_mul, Nat.cast_pow, pow_add] using mul_dvd_mul u v

def W (p : ℕ) (k d B : ℤ) (n : ℕ) (x : ZP) :=
  ∃ v : ℤ, PadicValGe p x v ∧ B ≤ k*v + d*n

lemma addW (h : W p k d B n x) (g : W p k d B n y) :
    W p k d B n (zpAdd p x y) := by
  obtain ⟨i, hi, u⟩ := h
  obtain ⟨j, hj, v⟩ := g
  refine ⟨_, plus hi hj, ?_⟩
  rcases min_choice i j with e | e <;> rw [e] <;> assumption

def Growth (p : ℕ) (k d : ℤ) (F : FSeries) :=
  ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, W p k d B n (F n)

lemma lower {F : FSeries} (h : Growth p k d F) :
    ∃ M : ℤ, ∀ n, W p k d M n (F n) := by
  have aux : ∀ (N : ℕ) (C : ℤ), (∀ n ≥ N, W p k d C n (F n)) → ∃ M : ℤ, ∀ n, W p k d M n (F n) := by
   intro N
   induction N with
   | zero => intro C hN; exact ⟨C, fun n => hN n (Nat.zero_le _)⟩
   | succ N ih =>
     intro C hN
     let v := -((F N).2 : ℤ)
     let M := k*v + d*N
     have H : ∃ L : ℤ, ∀ n ≥ N, W p k d L n (F n) := by
       refine ⟨min C M, fun n hn => ?_⟩
       rcases hn.eq_or_lt with rfl | lt
       · exact ⟨v, Or.inr ⟨0, by simp [v], by simp⟩, min_le_right _ _⟩
       · obtain ⟨i, hi, u⟩ := hN n lt
         exact ⟨i, hi, (min_le_left _ _).trans u⟩
     obtain ⟨L, hL⟩ := H
     exact ih L hL
  obtain ⟨N, hN⟩ := h 0
  exact aux N 0 hN

lemma sumW (hk : 1 ≤ k) {g : ℕ → ZP} (r : ℕ) (h : ∀ i < r, W p k d B n (g i)) :
    W p k d B n (zpSum p g r) := by
  induction r with
  | zero =>
    exact ⟨max 0 (B-d*n), Or.inl rfl, by
      have := mul_le_mul_of_nonneg_right hk (show 0 ≤ max 0 (B-d*n) by omega)
      rw [one_mul] at this
      omega⟩
  | succ r ih =>
    rw [zpSum]
    exact addW (ih fun i hi => h i (by omega)) (h r (by omega))

lemma productW {i j : ℕ} (e : i+j = n) (h : W p k d a i x)
    (g : W p k d b j y) (l : B ≤ a+b) : W p k d B n (zpMul x y) := by
  obtain ⟨u, hu, s⟩ := h
  obtain ⟨v, hv, t⟩ := g
  refine ⟨_, times hu hv, ?_⟩
  rw [← e, Nat.cast_add, mul_add, mul_add]
  linarith

lemma closure {F G : FSeries} (hk : 1 ≤ k) (h : Growth p k d F) (g : Growth p k d G) :
    Growth p k d (fsAdd p F G) ∧ Growth p k d (fsNeg F) ∧ Growth p k d (fsMul p F G) := by
  refine ⟨fun B => ?_, fun B => ?_, fun B => ?_⟩
  · obtain ⟨N, u⟩ := h B
    obtain ⟨M, v⟩ := g B
    exact ⟨N+M, fun n hn => addW (u n (by omega)) (v n (by omega))⟩
  · obtain ⟨N, u⟩ := h B
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨a, ha, l⟩ := u n hn
    exact ⟨a, by simpa [fsNeg, zpNeg, PadicValGe] using ha, l⟩
  · obtain ⟨a, u⟩ := lower h
    obtain ⟨b, v⟩ := lower g
    obtain ⟨N, s⟩ := h (B-b)
    obtain ⟨M, t⟩ := g (B-a)
    refine ⟨N+M, fun n hn => sumW hk (n+1) ?_⟩
    intro i hi
    by_cases c : N ≤ i
    · exact productW (by omega) (s i c) (v (n-i)) (by omega)
    · exact productW (by omega) (u i) (t (n-i) (by omega)) (by omega)

lemma tate {F : FSeries} : IsTate p F ↔ Growth p 1 0 F := by
  constructor
  · intro h B
    obtain ⟨N, u⟩ := h B
    exact ⟨N, fun n hn => ⟨B, u n hn, by simp⟩⟩
  · intro h B
    obtain ⟨N, u⟩ := h B
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨v, hv, l⟩ := u n hn
    obtain ⟨m, hm, hd⟩ := witness hv
    simp at l
    exact Or.inr ⟨m, by omega, by simpa using hd⟩

lemma disk {F : FSeries} : IsOpenDisk p F ↔ ∀ r : ℕ, 1 ≤ r → Growth p r 1 F := by
  simp [IsOpenDisk, Growth, W]

def invShift (p : ℕ) (z : ℕ → FSeries) (n : ℕ) : ℕ → ZP
  | 0 => z n 0
  | m+1 => zpAdd p (z n (m+1)) (invShift p z (n+1) m)

lemma solves (p : ℕ) (z : ℕ → FSeries) (n : ℕ) :
    fsEq p (shiftOp p (invShift p z) n) (z n) := by
  intro m
  cases m <;> simp [shiftOp, fsShift, invShift, zpSub, zpNeg, zpAdd, zpEq, zpZero, pow_add]
  ring

lemma invW {z : ℕ → FSeries} (m : ℕ)
    (h : ∀ i ≤ m, ∀ j, W p k 1 B m (z j i)) (j : ℕ) :
    W p k 1 B m (invShift p z j m) := by
  induction m generalizing j B with
  | zero => exact h 0 le_rfl j
  | succ m ih =>
    rw [invShift]
    apply addW (h _ le_rfl j)
    have H : ∀ i ≤ m, ∀ l, W p k 1 (B-1) m (z l i) := by
      intro i hi l
      obtain ⟨v, hv, u⟩ := h i (by omega) l
      simp only [one_mul, Nat.cast_succ] at u
      exact ⟨v, hv, by rw [one_mul]; omega⟩
    obtain ⟨v, hv, u⟩ := ih H (j+1)
    rw [one_mul] at u
    exact ⟨v, hv, by rw [one_mul, Nat.cast_succ]; omega⟩

lemma bounded {z : ℕ → FSeries} (h : IsBoundedOpenDiskSeq p z) :
    IsBoundedOpenDiskSeq p (invShift p z) := by
  intro r hr
  obtain ⟨⟨M, u⟩, t⟩ := h r hr
  constructor
  · refine ⟨M, fun j m => ?_⟩
    suffices W p r 1 M m (invShift p z j m) by simpa [W] using this
    apply invW
    intro i hi l
    obtain ⟨v, hv, e⟩ := u l i
    exact ⟨v, hv, by rw [one_mul]; omega⟩
  · intro B
    obtain ⟨N, s⟩ := t B
    refine ⟨N+(B-M).toNat, fun j m hm => ?_⟩
    suffices W p r 1 B m (invShift p z j m) by simpa [W] using this
    apply invW
    intro i hi l
    by_cases c : N ≤ i
    · obtain ⟨v, hv, e⟩ := s l i c
      exact ⟨v, hv, by rw [one_mul]; omega⟩
    · obtain ⟨v, hv, e⟩ := u l i
      exact ⟨v, hv, by rw [one_mul]; omega⟩

lemma unitBound (hp : 2 ≤ p) (h : PadicValGe p (1,n) a) : a + n ≤ 0 := by
  obtain ⟨m, hm, hd⟩ := witness h
  change (p : ℤ)^m ∣ 1 at hd
  cases m with
  | zero => simpa using hm
  | succ m =>
    have e : (p : ℤ) ∣ 1 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) hd
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) e
    omega

end OMA.Aux_mo_503448

open OMA.Aux_mo_503448

theorem OMA.solution : type_of% @OMA.S_mo_503448.main := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z => ⟨invShift p z, solves p z⟩,
    fun z h => ⟨invShift p z, bounded h, solves p z⟩, ?_⟩
  · intro F G h g
    simp only [tate] at *
    exact closure le_rfl h g
  · intro F G h g
    have H := fun (r : ℕ) (hr : 1 ≤ r) => closure (show (1 : ℤ) ≤ ↑(r : ℕ) by omega)
      (disk.mp h r hr) (disk.mp g r hr)
    exact ⟨disk.mpr fun r hr => (H r hr).1, disk.mpr fun r hr => (H r hr).2.1,
      disk.mpr fun r hr => (H r hr).2.2⟩
  · rintro F ⟨N, u⟩ B
    exact ⟨N, fun n hn => Or.inl (by simpa [zpEq, zpZero] using u n hn)⟩
  · intro F h r _ B
    obtain ⟨N, u⟩ := h 0
    exact ⟨N+B.toNat, fun n hn => ⟨0, u n (by omega), by rw [mul_zero]; omega⟩⟩
  · refine ⟨fun n => ((p : ℤ)^n, 0), fun B => ⟨B.toNat, fun n hn =>
      Or.inr ⟨n, by simp; omega, by simp⟩⟩, ?_⟩
    rintro ⟨N, u⟩
    have e := u N le_rfl
    simp [zpEq, zpZero, show p ≠ 0 by omega] at e
  · refine ⟨fun _ => (1,0), fun r _ B => ⟨B.toNat, fun n hn =>
      ⟨0, Or.inr ⟨0, by simp, by simp⟩, by rw [mul_zero]; omega⟩⟩, ?_⟩
    intro h
    obtain ⟨N, u⟩ := h 1
    have := unitBound hp (u N le_rfl)
    omega
  · refine ⟨fun n => (1,n), ?_⟩
    intro h
    obtain ⟨N, u⟩ := h 1 le_rfl 1
    obtain ⟨v, hv, e⟩ := u N le_rfl
    have := unitBound hp hv
    norm_num at e
    omega
  · intro y h j m
    induction m generalizing j with
    | zero => simpa [shiftOp, fsShift, zpSub, zpAdd, zpNeg, zpEq, zpZero] using h j 0
    | succ m ih =>
      have u := ih (j+1)
      have e := h j (m+1)
      simp [shiftOp, fsShift, zpSub, zpAdd, zpNeg, zpEq, zpZero] at u e ⊢
      have hp' : p ≠ 0 := by omega
      simpa [u, hp'] using e
  · exact ⟨fun _ _ => (1,0), fun _ _ => Or.inr ⟨0, by simp, by simp⟩,
      by simp [laurentShiftOp, lsShift, zpSub, zpAdd, zpNeg, zpEq, zpZero],
      by simp [zpEq, zpZero]⟩
