import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R1

def W (r : ℕ) : ℕ := Nat.rec 128 (fun _ g => Nat.div (Nat.add g (Nat.div r g)) 2) 5

def S (n u v : ℕ) (w := W (Nat.div (Nat.sub (Nat.sub (Nat.add (Nat.mul 840 n) 844) (Nat.mul 21 (Nat.mul u u))) (Nat.mul 280 (Nat.mul v v))) 15)) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.mul 21 (Nat.mul u u)) (Nat.mul 280 (Nat.mul v v))) (Nat.mul 15 (Nat.mul w w))) (Nat.add (Nat.mul 840 n) 844)

theorem C {n u v w} (h : S n u v w) : 21 * (u : ℤ) ^ 2 + 280 * (v : ℤ) ^ 2 + 15 * (w : ℤ) ^ 2 = 840 * n + 844 := by
  simp [S] at h
  zify at h
  linear_combination h

def D (n : ℕ) : Bool := (List.range 40).any fun i => (List.range 37).any fun j => S n (5*i+2+(i+1)%2) (j+j/2+1)

theorem G {f : ℕ → Bool} {a c : ℕ} (b) (h : (List.range' a (b - a)).all f) (g : ∀ n, b ≤ n → n < c → f n) : ∀ n, a ≤ n → n < c → f n :=
  fun n d e => if i : n < b then List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨d, by omega⟩) else g n (by omega) e

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R1_H1_R1.H1 := by
  have : ∀ n, 0 ≤ n → n < 1001 → D n := G 250 (by decide +kernel) <| G 500 (by decide +kernel) <| G 750 (by decide +kernel) <| G 1001 (by decide +kernel) fun _ _ _ => by omega
  intro n h
  have := this n (by omega) (by omega)
  simp [D] at this
  obtain ⟨i, -, j, -, e⟩ := this
  exact ⟨_, _, _, C e, by omega⟩
