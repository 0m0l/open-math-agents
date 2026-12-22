import OMAStatements.S_mo_151337
import Mathlib
open OMA.S_mo_151337
private def pot (s : State) : ℕ := (s.map (fun x => x.2 * 2^x.1)).sum
private theorem change (s : State) (i : Fin s.length) (k : ℕ) :
 pot (addBatch s i k) = pot s + (1+2*k)*2^s[i].1 ∧ mass (addBatch s i k) = mass s + 1+k := by
  have aux (f : ℕ × ℕ → ℕ) (x : ℕ × ℕ) : ((s.set i x).map f).sum + f s[i] = (s.map f).sum + f x := by
    induction s with
    | nil => have hi := i.isLt; simp at hi
    | cons a l ih =>
      obtain ⟨i,h⟩ := i
      cases i with
      | zero => simp [Nat.add_comm, Nat.add_left_comm]
      | succ i =>
        have hh := ih ⟨i,by simpa using h⟩
        simp_all [List.set, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have h := aux (fun x => x.2 * 2^x.1) (s[i].1,s[i].2+1)
  have g := aux Prod.snd (s[i].1,s[i].2+1)
  simp [pot,mass,addBatch,List.map_replicate,pow_succ,Nat.add_mul] at *
  constructor <;> nlinarith
private theorem big (s : State) (h : ∀ x ∈ s, 1 ≤ x.2) (hn : s ≠ []) : 2^height s ≤ pot s := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    have ha := h a (by simp)
    cases l with
    | nil => simp [height,pot]; nlinarith [Nat.one_le_two_pow (n := a.1)]
    | cons b t =>
      have hh := ih (by grind) (by simp)
      simp only [height,List.map_cons,List.foldr_cons,pot,List.sum_cons] at *
      rcases le_total a.1 (max b.1 ((List.map Prod.fst t).foldr max 0)) with e|e
      · rw [max_eq_right e]; omega
      · rw [max_eq_left e]
        have hpow : 2^a.1 ≤ a.2 * 2^a.1 := Nat.le_mul_of_pos_left _ ha
        omega
private theorem estimate {b : ℕ} (p : Fin (b+1) → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (N : ℕ) (f : State → ℝ) (A : ℝ) (hA : 0 ≤ A)
 (hf : ∀ s, (∀ x ∈ s, 1 ≤ x.2) → s ≠ [] → f s ≤ A * pot s) : ∀ r t s, r+t=N → t+1 ≤ mass s → (∀ x ∈ s, 1 ≤ x.2) → s ≠ [] → avg p f r s ≤ A * pot s * (((N+1 : ℝ)/(t+1))^(1+2*b)) := by
  intro r
  induction r with
  | zero =>
    intro t s ht hm hw hn
    have eq : N = t := by omega
    subst N
    simpa [avg, div_self (show (t:ℝ)+1 ≠ 0 by positivity)] using hf s hw hn 
  | succ r ih =>
    intro t s ht hm hw hn
    let D := 1+2*b
    let R : ℝ := ((N+1 : ℝ)/(t+1+1))^D
    have hm' : (0:ℝ) < mass s := by exact_mod_cast (by omega : 0 < mass s)
    have step (i : Fin s.length) (j : Fin (b+1)) := ih (t+1) (addBatch s i j) (by omega) (by rw [(change ..).2]; omega) (by intro x hx; simp [addBatch] at hx; grind [List.mem_set]) (by simp [addBatch]; grind)
    have bound (i : Fin s.length) : (∑ j, p j * avg p f r (addBatch s i j.val)) ≤ (A * ((pot s : ℝ)+ D * (2:ℝ)^s[i].1))*R := by
      calc
       _ ≤ ∑ j, p j * ((A * ((pot s : ℝ)+ D * (2:ℝ)^s[i].1))*R) := by
        apply Finset.sum_le_sum; intro j _; apply mul_le_mul_of_nonneg_left _ (hp j)
        apply (step i j).trans
        rw [(change ..).1]; push_cast; dsimp [R,D]; gcongr; norm_num; omega
       _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    have sums (g : ℕ × ℕ → ℕ) : ∑ i : Fin s.length, g s[i] = (s.map g).sum := by rw [← List.sum_ofFn]; change (List.ofFn (g ∘ s.get)).sum = _; rw [← List.map_ofFn,List.ofFn_get] 
    have sm := sums Prod.snd
    have sp := sums (fun x => x.2*2^x.1)
    change _ = mass s at sm
    change _ = pot s at sp
    have hsm : ∑ i : Fin s.length, (s[i].2 : ℝ) = mass s := by exact_mod_cast sm
    have hsp : ∑ i : Fin s.length, (s[i].2 : ℝ)*2^s[i].1 = pot s := by exact_mod_cast sp
    have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(t+1) by linarith [show (0:ℝ) ≤ 1/(t+1) by positivity]) D
    calc
     _ ≤ ∑ i : Fin s.length, (s[i].2 : ℝ)/mass s * ((A * ((pot s : ℝ)+ D * (2:ℝ)^s[i].1))*R) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (by positivity)
     _ = A * pot s * R * (1 + D / (mass s : ℝ)) := by
       simp_rw [show ∀ i : Fin s.length, (s[i].2 : ℝ)/mass s * ((A * ((pot s : ℝ)+ D * (2:ℝ)^s[i].1))*R) = s[i].2 * (A*pot s*R/mass s) + ((s[i].2:ℝ)*2^s[i].1)*(A*R*D/mass s) by intro; ring]
       rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hsm,hsp]; field_simp <;> ring
     _ ≤ A * pot s * R * (1 + D / (t+1 : ℝ)) := by gcongr; exact_mod_cast hm
     _ ≤ A * pot s * R * (1 + 1 / (t+1 : ℝ))^D := by gcongr; simpa [div_eq_mul_inv] using bern
     _ = _ := by dsimp [R,D]; rw [mul_assoc,← mul_pow]; congr 2 <;> field_simp <;> ring
 theorem OMA.solution : type_of% @OMA.S_mo_151337.main := by
  intro b p hp hs
  let d := 1+2*b+2
  refine ⟨d / Real.log 2, by positivity, ?_⟩
  intro n
  have hn : (0:ℝ) < n+1 := by positivity
  have e := estimate p hp hs n (fun s => if (d:ℝ)/Real.log 2 * Real.log (n+1) < height s then 1 else 0) (1/(n+1 : ℝ)^d) (by positivity) (by
    intro s hw hne; split_ifs with h
    · have hh : Real.log ((n+1 : ℝ)^d) < Real.log ((2:ℝ)^height s) := by
        rw [Real.log_pow,Real.log_pow]; have hh := (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (show (d:ℝ)*Real.log (n+1)/Real.log 2 < height s by simpa [div_mul_eq_mul_div] using h); linarith
      have hh' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh
      have hb : (2:ℝ)^height s ≤ pot s := by exact_mod_cast big s hw hne
      rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]; linarith
    · positivity) n 0 [(0,1)] (by omega) (by decide) (by simp) (by decide)
  simp [pot,d,pow_add] at e ⊢; convert e using 1 <;> field_simp <;> ring
