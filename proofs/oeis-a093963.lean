import OMAStatements.S_oeis_a093963


open Finset OMA.S_oeis_a093963

def K (n d : ℕ) : ℤ := (d.factorial : ℤ) * ((n-d).choose d : ℕ)
def G (n : ℕ) : ℤ := ∑ d ∈ range (n+1), K n d
def H (n : ℕ) : ℤ := ∑ d ∈ range (n+1), (d : ℤ)*K n d

lemma kv {n d : ℕ} (h : n < 2*d) : K n d = 0 := by
  simp [K, Nat.choose_eq_zero_of_lt (show n-d < d by omega)]

lemma kp (n d : ℕ) :
    K (n+2) (d+1) = K (n+1) (d+1) + ((d:ℤ)+1)*K n d := by
  by_cases hd : d ≤ n
  · unfold K
    rw [show n+2-(d+1) = (n-d)+1 by omega,
      show n+1-(d+1) = n-d by omega,
      Nat.choose_succ_succ', Nat.factorial_succ]
    push_cast
    ring
  · rw [kv (n:=n+2) (d:=d+1) (by omega),
      kv (n:=n+1) (d:=d+1) (by omega),
      kv (n:=n) (d:=d) (by omega)]
    ring

lemma hE (n : ℕ) : H n = G (n+2) - G (n+1) - G n := by
  have e := sum_congr (s₁:=range (n+1)) rfl
    (fun d _ => kp n d)
  have h₁ : G (n+1) = (∑ d ∈ range (n+1), K (n+1) (d+1)) + K (n+1) 0 := by
    exact sum_range_succ' _ _
  have h₂ : G (n+2) = (∑ d ∈ range (n+1), K (n+2) (d+1)) + K (n+2) 0 := by
    unfold G
    rw [sum_range_succ, kv (n:=n+2) (d:=n+2) (by omega), add_zero]
    exact sum_range_succ' _ _
  simp_rw [add_mul, one_mul, sum_add_distrib] at e
  rw [h₁, h₂]
  simp only [K, Nat.sub_zero, Nat.choose_zero_right, Nat.factorial_zero,
    Nat.cast_one, one_mul] at e ⊢
  unfold G H
  simp only [K] at *
  linarith

lemma km (t d : ℕ) :
    ((t:ℤ)+1-d)*K t d = ((t:ℤ)+1-2*d)*K (t+1) d := by
  by_cases h : 2*d ≤ t+1
  · by_cases hd : d ≤ t
    · have e := Nat.choose_mul_succ_eq (t-d) d
      have e' := congrArg (fun z : ℕ => (z : ℤ)) e
      have hsub : d ≤ (t-d)+1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at e'
      have hz : t+1-d = (t-d)+1 := by omega
      unfold K
      rw [hz]
      push_cast [Nat.cast_sub hd] at e' ⊢
      linear_combination (d.factorial:ℤ) * e'
    · omega
  · rw [kv (n:=t) (d:=d) (by omega),
      kv (n:=t+1) (d:=d) (by omega)]
    ring

lemma gR (t : ℕ) :
    2*G (t+3)-3*G (t+2)-((t:ℤ)+2)*G (t+1)+((t:ℤ)+2)*G t = 0 := by
  have e := sum_congr (s₁:=range (t+1)) rfl
    (fun d _ => km t d)
  simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at e
  have htop : K (t+1) (t+1) = 0 := kv (by omega)
  have gnext : G (t+1) = ∑ d ∈ range (t+1), K (t+1) d := by
    simp [G, sum_range_succ _ (t+1), htop]
  have hnext : H (t+1) = ∑ d ∈ range (t+1), (d:ℤ)*K (t+1) d := by
    simp [H, sum_range_succ _ (t+1), htop]
  change ((t:ℤ)+1)*G t - H t = _ at e
  rw [← gnext, ← hnext, hE, hE] at e
  linear_combination e


def P (k d : ℕ) : ℕ := d.factorial * k.choose d
def Q (k d : ℕ) : ℕ := d * P k d

lemma pz {k d : ℕ} (hd : k < d) : P k d = 0 := by
  simp [P,Nat.choose_eq_zero_of_lt hd]

lemma p1 (k : ℕ) : P k 1 = k := by simp [P]

lemma inc {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (h : f 0 = 0) :
    ∑ d ∈ Icc 1 n, f d = ∑ d ∈ range (n+1), f d := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext d; simp; omega
  rw [he,sum_insert (by simp),h,zero_add]

lemma pt {k l : ℕ} (h : k+1 ≤ l) :
    ∑ d ∈ range l, Q k d = ∑ d ∈ range (k+1), Q k d := by
  symm
  apply sum_subset (range_mono h)
  intro d _ hd
  have hd' : k < d := by simpa using hd
  simp [Q,pz hd']

lemma ae {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    A k l = P k l + ∑ d ∈ range l, Q k d := by
  have hIcc (m : ℕ) :
      ∑ j ∈ Icc 1 m, j * j.factorial * k.choose j =
        ∑ j ∈ range (m+1), Q k j := by
    simpa only [Q,P,Nat.mul_assoc] using inc (Q k) m (by simp [Q])
  by_cases h₁ : k = 1
  · subst k
    by_cases h₂ : l = 1
    · subst l; decide
    · have hl' : 2 ≤ l := by omega
      rw [A,if_pos rfl,pz (by omega : 1 < l),zero_add,pt hl']
      decide
  by_cases h₂ : l = 1
  · subst l
    simp [A,h₁,P,Q]
  by_cases hkl : l ≤ k
  · have hp : 2 ≤ l ∧ l < k+1 := by omega
    rw [A,if_neg h₁,if_neg h₂,if_pos hp,hIcc,show l-1+1=l by omega]
    rfl
  · have hp : ¬ (2 ≤ l ∧ l < k+1) := by omega
    rw [A,if_neg h₁,if_neg h₂,if_neg hp,hIcc,pz (by omega : k < l),zero_add,pt (k:=k) (l:=l) (by omega)]

lemma ad {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (A k (l+1) : ℤ) - A k l =
      (P k (l+1) : ℤ) - P k l + (l : ℤ) * P k l := by
  rw [ae hk (by omega),ae hk hl,sum_range_succ]
  simp only [Nat.cast_add,Q,Nat.cast_mul]
  ring

lemma rs {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, f (n+1-k) = ∑ d ∈ Icc 1 n, f d := by
  apply sum_nbij' (fun k => n+1-k) (fun k => n+1-k)
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k _; rfl

lemma il {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 (n+1), f k = ∑ k ∈ Icc 1 n, f k + f (n+1) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext k; simp; omega
  rw [he,sum_insert (by simp),add_comm]

lemma ps (n : ℕ) :
    ∑ k ∈ Icc 1 n, (P k (n+1-k) : ℤ) = G (n+1) - 1 := by
  have h : ∑ k ∈ Icc 1 n, (P k (n+1-k) : ℤ) = ∑ d ∈ Icc 1 n, K (n+1) d := by
    rw [← rs n (K (n+1))]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,P,show n+1-(n+1-k)=k by omega]
  rw [h]
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  simp [G,sum_range_succ _ (n+1),he,sum_insert (by simp : 0 ∉ Icc 1 n),
    K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

lemma qs (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * P k (n+1-k) = H (n+1) := by
  have h : ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * P k (n+1-k) =
      ∑ d ∈ Icc 1 n, (d : ℤ)*K (n+1) d := by
    rw [← rs n (fun d => (d:ℤ)*K (n+1) d)]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,P,show n+1-(n+1-k)=k by omega]
  rw [h,inc _ n (by simp),H,sum_range_succ _ (n+1)]
  simp [K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

lemma adf (n : ℕ) : (a (n+1) : ℤ) - a n = G (n+2) - G (n+1) + H (n+1) := by
  have hd : ∑ k ∈ Icc 1 n, ((A k ((n+1)-k+1) : ℤ) - A k (n-k+1)) =
      ∑ k ∈ Icc 1 n, ((P k (n+2-k) : ℤ) - P k (n+1-k) +
        ((n+1-k : ℕ):ℤ)*P k (n+1-k)) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    simpa only [show (n+1)-k+1=(n+1-k)+1 by omega,show n-k+1=n+1-k by omega,
      show n+2-k=(n+1-k)+1 by omega] using ad hk₁ (l:=n+1-k) (by omega)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,ps,qs] at hd
  have htop := ps (n+1)
  rw [il] at htop
  simp only [show n+1+1-(n+1)=1 by omega,p1] at htop
  have hs : (A (n+1) 1 : ℤ) = (n+1:ℕ) := by
    rw [ae (by omega) (by decide),p1]
    simp [Q]
  unfold a
  simp only [Nat.cast_sum]
  rw [il]
  simp only [Nat.sub_self,zero_add,hs]
  linarith


theorem OMA.solution : type_of% @OMA.S_oeis_a093963.main := by
  have delta (t : ℕ) : (a (t+1) : ℤ) - a t = G (t+3) - 2*G (t+1) := by
    rw [adf,hE]
    ring
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  linear_combination (norm := (push_cast; ring_nf)) 2*delta (t+6) - 3*delta (t+5) - ((t:ℤ)+12)*delta (t+4) + ((t:ℤ)+14)*delta (t+3)
    + (2*(t:ℤ)+8)*delta (t+2) - (2*(t:ℤ)+8)*delta (t+1) + gR (t+6) - 4*gR (t+4) + 4*gR (t+2)
