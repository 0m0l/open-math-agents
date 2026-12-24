import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reused by lts-wiki: OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 states the same proposition as OMA.R_oeis_a246133_R1_H1_R2_H1_R1_H3_R1_H3_R1.H1,
-- solved in proofs/oeis-a246133.R1.H1.R2.H1.R1.H3.R1.H3.R1.H1.lean (LTS c088c3b). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c088c3bcb32a25c516c55a4aed44d0455b50f12c/proofs/oeis-a246133.R1.H1.R2.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

-- Credit: @Pampasgras

/-!
A kernel-checked search for Wolstenholme primes: for every prime 7 ≤ p < 2457600 other than 16843 and
2124679 the sum of k⁻³ over 1 ≤ k ≤ p/6 is nonzero modulo p.

Put C(h) = ∏ k³ and N(h) = C(h) ∑ k⁻³ over 1 ≤ k ≤ h (`cf`, `nf`), both scaled by 16843 · 2124679.
For p = 6h+1 or p = 6h+5 the sum vanishes modulo p exactly when p divides N(h). An accumulating
remainder tree gives (C(h), N(h)) modulo the candidates 6h+1 and 6h+5 (multiples of 5 are left out)
for all h in a chunk: product trees `Q` of the candidates and `Ac`, `As` of the steps, and the
residues pushed down by `T`. The test at h is y = gcd(N, q / gcd(C, q)), q the product of the
candidates of h. A prime candidate exceeds h, so it is coprime to C and survives in q / gcd(C, q);
y = 1 then says it does not divide N. Composite candidates and the two known Wolstenholme primes
are absorbed by gcd(C, q). `T` returns the product of all y, and each chunk is one kernel
evaluation showing that this product is 1. Chunk g starts from the exact prefix (`Pc`, `Ps`).
-/

namespace WS

def qA (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.succ (Nat.mul 6 h)) (r (Nat.succ h))
def qB (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5) (r (Nat.succ h))
def qC (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 6 h) 5) (r (Nat.succ h))
def lq : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g => qA (qB (qB (qB (qC g)))))

def Ψ : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
  (fun _ g h => Nat.mul (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))) (g (Nat.succ h)))
def ls : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun n g h => Nat.add (Ψ n (Nat.succ h))
    (Nat.mul (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))) (g (Nat.succ h))))

def sA (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.succ (Nat.mul 6 h)) (Nat.gcd C (Nat.succ (Nat.mul 6 h)))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def Ω (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5)
      (Nat.gcd C (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def sC (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.add (Nat.mul 6 h) 5) (Nat.gcd C (Nat.add (Nat.mul 6 h) 5))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def lw : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 1)
  (fun _ g => sA (Ω (Ω (Ω (sC g)))))

def β (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => Ψ (Nat.mul 5 b) h)
  (fun j g h => Nat.mul (g h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
def Γ (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => ls (Nat.mul 5 b) h)
  (fun j g h => Nat.add (Nat.mul (g h) (β b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
    (Nat.mul (β b j h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j))))))
def Q (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => lq b h)
  (fun j g h => Nat.mul (g h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
def T (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun h C N => lw b h C N)
  (fun j g h C N => Nat.mul (g h (Nat.mod C (Q b j h)) (Nat.mod N (Q b j h)))
    (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))
      (Nat.mod (Nat.mul C (β b j h)) (Q b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
      (Nat.mod (Nat.add (Nat.mul N (β b j h)) (Nat.mul C (Γ b j h)))
        (Q b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))))

def γ : ℕ → ℕ
  | 0 => 1
  | h+1 => γ h * ((h+1) * ((h+1) * (h+1)))
def δ : ℕ → ℕ
  | 0 => 0
  | h+1 => δ h * ((h+1) * ((h+1) * (h+1))) + γ h

def τ (a l c s : ℕ) : Prop := γ (a + l) = γ a * c ∧ δ (a + l) = δ a * c + γ a * s

lemma θ {a l c s l' c' s' : ℕ} (h1 : τ a l c s) (h2 : τ (a + l) l' c' s') :
    τ a (l + l') (c * c') (s * c' + c * s') := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  constructor
  · rw [← Nat.add_assoc, b1, a1]; ring
  · rw [← Nat.add_assoc, b2, a2, a1]; ring

lemma α0 (n h : ℕ) : Ψ (n+1) h = (h+1) * ((h+1) * (h+1)) * Ψ n (h+1) := rfl
lemma α1 (n h : ℕ) : ls (n+1) h = Ψ n (h+1) + (h+1) * ((h+1) * (h+1)) * ls n (h+1) := rfl

lemma β7 (n : ℕ) : ∀ h, τ h n (Ψ n h) (ls n h) := by
  induction n with
  | zero => intro h; exact ⟨(Nat.mul_one _).symm, by show δ h = δ h * 1 + γ h * 0; ring⟩
  | succ n ih =>
    intro h
    have e1 : τ h 1 ((h+1) * ((h+1) * (h+1))) 1 :=
      ⟨rfl, by show δ h * _ + γ h = δ h * _ + γ h * 1; ring⟩
    have e := θ e1 (ih (h+1))
    rw [Nat.add_comm 1 n, one_mul] at e
    rw [α0, α1]
    exact e

lemma α2 (b j h : ℕ) : β b (j+1) h = β b j h * β b j (h + 5*b*2^j) := rfl
lemma α3 (b j h : ℕ) :
    Γ b (j+1) h = Γ b j h * β b j (h + 5*b*2^j) + β b j h * Γ b j (h + 5*b*2^j) := rfl

lemma Ξ (b j : ℕ) : ∀ h, τ h (5*b*2^j) (β b j h) (Γ b j h) := by
  induction j with
  | zero =>
    intro h
    have e := β7 (5*b) h
    rw [show 5*b*2^0 = 5*b by ring]
    exact e
  | succ j ih =>
    intro h
    rw [show 5*b*2^(j+1) = 5*b*2^j + 5*b*2^j by ring, α2, α3]
    exact θ (ih h) (ih _)

def ε (h n : ℕ) : Prop := (n = 6*h+1 ∨ n = 6*h+5) ∧ ¬ 5 ∣ n

lemma α7 (h : ℕ) (h5 : h % 5 = 0) : ∀ n, ε h n → n ∣ 6*h+1 := by
  rintro n ⟨rfl | rfl, h5n⟩
  · exact dvd_rfl
  · exact absurd (by omega) h5n
lemma κ (h : ℕ) : ∀ n, ε h n → n ∣ 36*(h*(h+1))+5 := by
  rintro n ⟨rfl | rfl, -⟩
  · exact Dvd.intro (6*h+5) (by ring)
  · exact Dvd.intro_left (6*h+1) (by ring)
lemma α8 (h : ℕ) (h5 : h % 5 = 4) : ∀ n, ε h n → n ∣ 6*h+5 := by
  rintro n ⟨rfl | rfl, h5n⟩
  · exact absurd (by omega) h5n
  · exact dvd_rfl

lemma α4 (m h : ℕ) : lq (m+1) h = (6*h+1) * ((36*((h+1)*(h+1+1))+5) *
    ((36*((h+1+1)*(h+1+1+1))+5) * ((36*((h+1+1+1)*(h+1+1+1+1))+5) *
    ((6*(h+1+1+1+1)+5) * lq m (h+1+1+1+1+1))))) := rfl

lemma α9 (m : ℕ) : ∀ h0, h0 % 5 = 0 → ∀ h n, h0 ≤ h → h < h0 + 5*m → ε h n → n ∣ lq m h0 := by
  induction m with
  | zero => intro h0 _ h n h1 h2; omega
  | succ m ih =>
    intro h0 h5 h n h1 h2 hr
    rw [α4]
    obtain rfl | rfl | rfl | rfl | rfl | hh : h = h0 ∨ h = h0+1 ∨ h = h0+1+1 ∨ h = h0+1+1+1 ∨
        h = h0+1+1+1+1 ∨ h0+1+1+1+1+1 ≤ h := by omega
    · exact (α7 _ h5 n hr).mul_right _
    · exact ((κ _ n hr).mul_right _).mul_left _
    · exact (((κ _ n hr).mul_right _).mul_left _).mul_left _
    · exact ((((κ _ n hr).mul_right _).mul_left _).mul_left _).mul_left _
    · exact (((((α8 _ (by omega) n hr).mul_right _).mul_left _).mul_left _).mul_left _).mul_left _
    · exact (((((ih _ (by omega) h n hh (by omega) hr).mul_left _).mul_left _).mul_left _).mul_left _).mul_left _

lemma β0 (b j h : ℕ) : Q b (j+1) h = Q b j h * Q b j (h + 5*b*2^j) := rfl

lemma ρ (b j : ℕ) : ∀ h0, h0 % 5 = 0 → ∀ h n, h0 ≤ h → h < h0 + 5*b*2^j → ε h n →
    n ∣ Q b j h0 := by
  induction j with
  | zero => intro h0 h5 h n h1 h2 hr; exact α9 b h0 h5 h n h1 (by simpa using h2) hr
  | succ j ih =>
    intro h0 h5 h n h1 h2 hr
    rw [β0]
    have e : 5*b*2^(j+1) = 5*(b*2^j) + 5*(b*2^j) := by ring
    have e' : 5*b*2^j = 5*(b*2^j) := by ring
    by_cases hh : h < h0 + 5*b*2^j
    · exact (ih h0 h5 h n h1 hh hr).mul_right _
    · exact (ih (h0 + 5*b*2^j) (by omega) h n (by omega) (by omega) hr).mul_left _

def α : ℕ := 16843 * 2124679

def Φ (lo hi h C N : ℕ) : Prop :=
  ∀ h' n, lo ≤ h' → h' < hi → ε h' n → (C ≡ α * γ h [MOD n] ∧ N ≡ α * δ h [MOD n])
def ν (h : ℕ) : Prop := ∀ n, ε h n → n.Prime → n ≠ 16843 → n ≠ 2124679 → ¬ n ∣ δ h

lemma β1 (n : ℕ) (hn : n.Prime) : ∀ h, h < n → Nat.Coprime (γ h) n := by
  intro h
  induction h with
  | zero => intro _; exact Nat.coprime_one_left n
  | succ h ih =>
    intro hl
    have c := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero h) hl hn).symm
    exact (ih (by omega)).mul_left (c.mul_left (c.mul_left c))

lemma υ {lo hi q h C N : ℕ} (r : ℕ → ℕ → ℕ → ℕ) (hI : Φ lo hi h C N) (h1 : lo ≤ h) (h2 : h < hi)
    (hq : ∀ n, ε h n → n ∣ q)
    (hv : Nat.gcd N (q / Nat.gcd C q) *
      r (h+1) (C * ((h+1)*((h+1)*(h+1)))) (N * ((h+1)*((h+1)*(h+1))) + C) = 1) :
    ν h ∧ Φ lo hi (h+1) (C * ((h+1)*((h+1)*(h+1)))) (N * ((h+1)*((h+1)*(h+1))) + C) ∧
      r (h+1) (C * ((h+1)*((h+1)*(h+1)))) (N * ((h+1)*((h+1)*(h+1))) + C) = 1 := by
  refine ⟨?_, ?_, Nat.dvd_one.mp (Dvd.intro_left _ hv)⟩
  · intro n hr hp ne1 ne2 hd
    obtain ⟨hC, hN⟩ := hI h n h1 h2 hr
    have hlt : h < n := by rcases hr.1 with rfl | rfl <;> omega
    have nC : ¬ n ∣ C := by
      intro hc
      rcases (hp.dvd_mul).mp ((hC.dvd_iff dvd_rfl).mp hc) with h3 | h3
      · rcases (hp.dvd_mul).mp h3 with h4 | h4
        · exact ne1 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h4)
        · exact ne2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h4)
      · exact hp.one_lt.ne' (Nat.dvd_one.mp (((β1 n hp h hlt).symm).dvd_of_dvd_mul_right
          (by simpa using h3)) |> fun x => x)
    have hqd : n ∣ q / Nat.gcd C q := by
      have e : Nat.gcd C q * (q / Nat.gcd C q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right C q)
      rcases (hp.dvd_mul).mp (e ▸ hq n hr) with h3 | h3
      · exact absurd (h3.trans (Nat.gcd_dvd_left C q)) nC
      · exact h3
    have hN' : n ∣ N := (hN.dvd_iff dvd_rfl).mpr (hd.mul_left _)
    have := Nat.dvd_gcd hN' hqd
    rw [Nat.dvd_one.mp (Dvd.intro _ hv)] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h' n l1 l2 hr
    obtain ⟨hC, hN⟩ := hI h' n l1 l2 hr
    have a := hC.mul_right ((h+1)*((h+1)*(h+1)))
    have b := (hN.mul_right ((h+1)*((h+1)*(h+1)))).add hC
    rw [mul_assoc] at a
    rw [mul_assoc, ← mul_add] at b
    exact ⟨a, b⟩

lemma α5 (m : ℕ) : lw (m+1) = sA (Ω (Ω (Ω (sC (lw m))))) := rfl

lemma β8 (m : ℕ) : ∀ lo hi h0 C N, h0 % 5 = 0 → lo ≤ h0 → h0 + 5*m ≤ hi → Φ lo hi h0 C N →
    lw m h0 C N = 1 → ∀ h, h0 ≤ h → h < h0 + 5*m → ν h := by
  induction m with
  | zero => intro lo hi h0 C N _ _ _ _ _ h h1 h2; omega
  | succ m ih =>
    intro lo hi h0 C N h5 l1 l2 hI hv h h1 h2
    rw [α5] at hv
    obtain ⟨g0, i0, v0⟩ := υ (q := 6*h0+1) _ hI l1 (by omega) (α7 _ h5) hv
    obtain ⟨g1, i1, v1⟩ := υ (q := 36*((h0+1)*(h0+1+1))+5) _ i0 (by omega) (by omega) (κ _) v0
    obtain ⟨g2, i2, v2⟩ := υ (q := 36*((h0+1+1)*(h0+1+1+1))+5) _ i1 (by omega) (by omega) (κ _) v1
    obtain ⟨g3, i3, v3⟩ := υ (q := 36*((h0+1+1+1)*(h0+1+1+1+1))+5) _ i2 (by omega) (by omega) (κ _) v2
    obtain ⟨g4, i4, v4⟩ := υ (q := 6*(h0+1+1+1+1)+5) _ i3 (by omega) (by omega) (α8 _ (by omega)) v3
    have g5 := ih lo hi _ _ _ (by omega) (by omega) (by omega) i4 v4
    obtain rfl | rfl | rfl | rfl | rfl | hh : h = h0 ∨ h = h0+1 ∨ h = h0+1+1 ∨ h = h0+1+1+1 ∨
        h = h0+1+1+1+1 ∨ h0+1+1+1+1+1 ≤ h := by omega
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5 h hh (by omega)

lemma β2 (b j h C N : ℕ) : T b (j+1) h C N =
    T b j h (C % Q b j h) (N % Q b j h) *
    T b j (h + 5*b*2^j) ((C * β b j h) % Q b j (h + 5*b*2^j))
      ((N * β b j h + C * Γ b j h) % Q b j (h + 5*b*2^j)) := rfl

lemma γ0 (b j : ℕ) : ∀ h0 C N, h0 % 5 = 0 → Φ h0 (h0 + 5*b*2^j) h0 C N → T b j h0 C N = 1 →
    ∀ h, h0 ≤ h → h < h0 + 5*b*2^j → ν h := by
  induction j with
  | zero =>
    intro h0 C N h5 hI hv h l1 l2
    exact β8 b h0 _ h0 C N h5 le_rfl (by simp) hI hv h l1 (by simpa using l2)
  | succ j ih =>
    intro h0 C N h5 hI hv h l1 l2
    rw [β2] at hv
    have e : 5*b*2^(j+1) = 5*(b*2^j) + 5*(b*2^j) := by ring
    have e' : 5*b*2^j = 5*(b*2^j) := by ring
    by_cases hh : h < h0 + 5*b*2^j
    · refine ih h0 _ _ h5 ?_ (Nat.dvd_one.mp (Dvd.intro _ hv)) h l1 hh
      intro h' n ψ Θ hr
      obtain ⟨hC, hN⟩ := hI h' n ψ (by omega) hr
      have d := ρ b j h0 h5 h' n ψ Θ hr
      exact ⟨((Nat.mod_modEq _ _).of_dvd d).trans hC, ((Nat.mod_modEq _ _).of_dvd d).trans hN⟩
    · refine ih (h0 + 5*b*2^j) _ _ (by omega) ?_ (Nat.dvd_one.mp (Dvd.intro_left _ hv)) h (by omega) (by omega)
      intro h' n ψ Θ hr
      obtain ⟨hC, hN⟩ := hI h' n (by omega) (by omega) hr
      have d := ρ b j (h0 + 5*b*2^j) (by omega) h' n ψ Θ hr
      obtain ⟨e1, e2⟩ := Ξ b j h0
      refine ⟨((Nat.mod_modEq _ _).of_dvd d).trans ?_, ((Nat.mod_modEq _ _).of_dvd d).trans ?_⟩
      · rw [e1, ← mul_assoc]; exact hC.mul_right _
      · rw [e2, mul_add, ← mul_assoc, ← mul_assoc]; exact (hN.mul_right _).add (hC.mul_right _)

lemma η (b j h0 c s : ℕ) (h5 : h0 % 5 = 0) (he : τ 0 h0 c s)
    (hv : T b j h0 ((α * c) % Q b j h0) ((α * s) % Q b j h0) = 1) :
    ∀ h, h0 ≤ h → h < h0 + 5*b*2^j → ν h := by
  refine γ0 b j h0 _ _ h5 ?_ hv
  intro h' n ψ Θ hr
  have d := ρ b j h0 h5 h' n ψ Θ hr
  obtain ⟨e1, e2⟩ := he
  rw [Nat.zero_add] at e1 e2
  refine ⟨((Nat.mod_modEq _ _).of_dvd d).trans ?_, ((Nat.mod_modEq _ _).of_dvd d).trans ?_⟩
  · rw [e1]; show _ ≡ α * (1 * c) [MOD n]; rw [one_mul]
  · rw [e2]; show _ ≡ α * (0 * c + 1 * s) [MOD n]; rw [zero_mul, zero_add, one_mul]

lemma γ1 (p : ℕ) (hp : p.Prime) : ∀ h, h < p →
    ((δ h : ℕ) : ZMod p) = (γ h : ZMod p) * ∑ k ∈ Finset.Ico 1 (h+1), ((k : ZMod p))⁻¹ ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  induction h with
  | zero => intro _; simp [δ]
  | succ h ih =>
    intro hl
    have hx : ((h+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos h) hl
    rw [Finset.sum_Ico_succ_top (by omega)]
    show ((δ h * ((h+1) * ((h+1) * (h+1))) + γ h : ℕ) : ZMod p) =
      ((γ h * ((h+1) * ((h+1) * (h+1))) : ℕ) : ZMod p) * _
    push_cast at hx ⊢
    rw [ih (by omega)]
    field_simp

lemma γ4 (B : ℕ) (hB : ∀ h, h < B → ν h) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hlt : p < 6 * B)
    (ne1 : p ≠ 16843) (ne2 : p ≠ 2124679) :
    (∑ k ∈ Finset.Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3) ≠ 0 := by
  intro hs
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have h5 := hp.eq_one_or_self_of_dvd 5
  have hr : ε (p/6) p := ⟨by omega, by omega⟩
  refine hB (p/6) (by omega) p hr hp ne1 ne2 ?_
  have := γ1 p hp (p/6) (by omega)
  rw [hs, mul_zero] at this
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

def Δ (b j : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1
  (fun g c => Nat.mul c (β b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
def Ps (b j : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
  (fun g s => Nat.add (Nat.mul s (β b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
    (Nat.mul (Δ b j g) (Γ b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j))))))

lemma ο (b j g : ℕ) : τ 0 (g * (5*b*2^j)) (Δ b j g) (Ps b j g) := by
  induction g with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨(Nat.mul_one _).symm, by show δ 0 = δ 0 * 1 + γ 0 * 0; ring⟩
  | succ g ih =>
    have e := θ ih (Ξ b j (0 + g * (5*b*2^j)))
    rw [Nat.zero_add] at e
    rw [Nat.succ_mul]
    exact e

set_option maxHeartbeats 0 in
def k0 : PLift (T 2 13 0 ((α * Δ 2 13 0) % Q 2 13 0) ((α * Ps 2 13 0) % Q 2 13 0) = 1) :=
  ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ψ : PLift (T 2 13 81920 ((α * Δ 2 13 1) % Q 2 13 81920) ((α * Ps 2 13 1) % Q 2 13 81920) = 1) :=
  ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def Θ : PLift (T 2 13 163840 ((α * Δ 2 13 2) % Q 2 13 163840) ((α * Ps 2 13 2) % Q 2 13 163840) = 1) :=
  ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k3 : PLift (T 2 13 245760 ((α * Δ 2 13 3) % Q 2 13 245760) ((α * Ps 2 13 3) % Q 2 13 245760) = 1) :=
  ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k4 : PLift (T 2 13 327680 ((α * Δ 2 13 4) % Q 2 13 327680) ((α * Ps 2 13 4) % Q 2 13 327680) = 1) :=
  ⟨by decide +kernel⟩
lemma γ5 : ∀ h, h < 409600 → ν h := by
  intro h hl
  obtain h1 | h1 | h1 | h1 | h1 : h < 81920 ∨ (81920 ≤ h ∧ h < 163840) ∨ (163840 ≤ h ∧ h < 245760) ∨ (245760 ≤ h ∧ h < 327680) ∨ (327680 ≤ h ∧ h < 409600) := by omega
  · exact η 2 13 0 _ _ (by norm_num) (ο 2 13 0) k0.down h (by omega) (by norm_num; omega)
  · exact η 2 13 81920 _ _ (by norm_num) (ο 2 13 1) ψ.down h (by omega) (by norm_num; omega)
  · exact η 2 13 163840 _ _ (by norm_num) (ο 2 13 2) Θ.down h (by omega) (by norm_num; omega)
  · exact η 2 13 245760 _ _ (by norm_num) (ο 2 13 3) k3.down h (by omega) (by norm_num; omega)
  · exact η 2 13 327680 _ _ (by norm_num) (ο 2 13 4) k4.down h (by omega) (by norm_num; omega)

end WS

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun p hp h7 hl => WS.γ4 409600 WS.γ5 p hp h7 (by omega)
