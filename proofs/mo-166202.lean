import OMAStatements.S_mo_166202
import Mathlib

/-!
One row addition supplies a nonzero pivot. Three further transvections give
the matrix with that pivot. Each transvection is a power of a supplied
generator, and the binary instructions compute that power in two registers.
-/

open OMA.S_mo_166202 Matrix

private theorem emit_run {p : ℕ} (u v : ZMod p) (op : Op) (G : Mat p)
    (hop : ∀ A B, step u v (A,B) op = (A,B*G)) (b n : ℕ) (hn : n < 2^b)
    (A : Mat p) (tail : List Op) :
    (emit op b n tail).foldl (step u v) (A,1) =
      tail.foldl (step u v) (A,G^n) := by
  induction b generalizing n tail with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, emit]
  | succ b ih =>
    have hn' : n / 2 < 2^b := by rw [pow_succ] at hn; omega
    rw [emit, ih _ hn']
    by_cases h : n % 2 = 1
    · simp only [if_pos h, List.foldl_cons]
      change tail.foldl _ (step u v (A,G^(n/2)*G^(n/2)) op) = _
      rw [hop, ← pow_add, ← pow_succ, show n/2 + n/2 + 1 = n by omega]
    · simp only [if_neg h, List.foldl_cons]
      change tail.foldl _ (A,G^(n/2)*G^(n/2)) = _
      rw [← pow_add, show n/2 + n/2 = n by omega]

private theorem emit_length (g : Op) (b n : ℕ) (tail : List Op) :
    (emit g b n tail).length ≤ 2*b + tail.length := by
  induction b generalizing n tail with
  | zero => simp [emit]
  | succ b ih =>
    rw [emit]
    apply (ih _ _).trans
    split_ifs <;> simp <;> omega

private theorem block_length {p : ℕ} (op : Op) (x : ZMod p) :
    (block op x).length ≤ 2 * (Nat.log 2 p + 1) + 2 := by
  have h := emit_length op (Nat.log 2 p + 1) x.val [.saveProduct]
  simpa [block] using (show (emit op (Nat.log 2 p + 1) x.val [.saveProduct]).length + 1 ≤
    2 * (Nat.log 2 p + 1) + 2 by simp only [List.length_cons, List.length_nil] at h; omega)

private theorem block_run {p : ℕ} [Fact p.Prime] (u v : ZMod p) (op : Op) (G : Mat p)
    (hop : ∀ A B, step u v (A,B) op = (A,B*G)) (x : ZMod p) (A B : Mat p) :
    (block op x).foldl (step u v) (A,B) = (A*G^x.val,G^x.val) := by
  have hx := (ZMod.val_lt x).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
  simpa [block, step] using emit_run u v op G hop _ _ hx A [.saveProduct]

private theorem up_pow {p : ℕ} (u : ZMod p) (n : ℕ) : up u ^ n = up ((n : ZMod p)*u) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem low_pow {p : ℕ} (v : ZMod p) (n : ℕ) : low v ^ n = low ((n : ZMod p)*v) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [low]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [low, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem pivot {p : ℕ} [Fact p.Prime] (M : Mat p) (hM : M.det = 1)
    (t : ZMod p) (h : M 1 0 + t * M 0 0 ≠ 0) :
    low (-t) * up ((M 0 0 - 1) / (M 1 0 + t * M 0 0)) * low (M 1 0 + t * M 0 0) *
      up ((M 1 1 + t * M 0 1 - 1) / (M 1 0 + t * M 0 0)) = M := by
  rw [Matrix.det_fin_two] at hM
  let c := M 1 0 + t * M 0 0
  let x := (M 0 0 - 1) / c
  let y := (M 1 1 + t * M 0 1 - 1) / c
  have hx : x*c = M 0 0 - 1 := div_mul_cancel₀ _ h
  have hy : y*c = M 1 1 + t * M 0 1 - 1 := div_mul_cancel₀ _ h
  have hb : x + M 0 0 * y = M 0 1 := by
    apply mul_right_cancel₀ (show c ≠ 0 from h)
    calc
      _ = x*c + M 0 0*(y*c) := by ring
      _ = M 0 1*c := by rw [hx, hy]; dsimp [c]; linear_combination hM
  have mul₁ : up x * low c = !![M 0 0, x; c, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [up,low,Matrix.mul_apply,Fin.sum_univ_two] <;>
      linear_combination hx
  have mul₂ : (!![M 0 0, x; c, 1] : Mat p) * up y =
      !![M 0 0, M 0 1; c, M 1 1 + t * M 0 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [up,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination hb | linear_combination hy
  change low (-t) * up x * low c * up y = M
  calc
    _ = low (-t) * ((up x * low c) * up y) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [mul₁, mul₂]
      ext i j; fin_cases i <;> fin_cases j <;> simp [low,c,Matrix.mul_apply,Fin.sum_univ_two]

theorem OMA.solution : type_of% @OMA.S_mo_166202.main := by
  intro p hp u v hu hv M hM
  let t : ZMod p := if M 1 0 = 0 then 1 else 0
  let c := M 1 0 + t * M 0 0
  have hc : c ≠ 0 := by
    by_cases h : M 1 0 = 0
    · have det := hM
      rw [Matrix.det_fin_two, h] at det
      simpa [c,t,h] using (show M 0 0 ≠ 0 by intro e; simp [e] at det)
    · simp [c,t,h]
  have ublock (x : ZMod p) (A B : Mat p) :
      (block .timesUpper (x/u)).foldl (step u v) (A,B) = (A*up x,up x) := by
    simpa [up_pow, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hu] using
      block_run u v .timesUpper (up u) (fun _ _ => rfl) (x/u) A B
  have lblock (x : ZMod p) (A B : Mat p) :
      (block .timesLower (x/v)).foldl (step u v) (A,B) = (A*low x,low x) := by
    simpa [low_pow, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hv] using
      block_run u v .timesLower (low v) (fun _ _ => rfl) (x/v) A B
  constructor
  · change ((block .timesLower (-t/v) ++ block .timesUpper ((M 0 0-1)/c/u) ++
      block .timesLower (c/v) ++ block .timesUpper ((M 1 1+t*M 0 1-1)/c/u)).foldl _ (1,1)).1 = M
    simp only [List.foldl_append, lblock, ublock, one_mul]
    exact pivot M hM t hc
  · dsimp only [compile]
    simp only [List.length_append]
    have h₁ := block_length .timesLower (-t/v)
    have h₂ := block_length .timesUpper ((M 0 0-1)/c/u)
    have h₃ := block_length .timesLower (c/v)
    have h₄ := block_length .timesUpper ((M 1 1+t*M 0 1-1)/c/u)
    dsimp [c,t] at h₁ h₂ h₃ h₄
    omega
