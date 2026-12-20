import OMAReductions.R_oeis_a290342_R2_H1_R1

-- Step oeis-a290342.R2.H1.R1.H3: hypothesis H3 of reduction oeis-a290342.R2.H1.R1
-- Credit: @huurou

private def BinaryNorm (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a^2 + 2*b^2

private theorem sq_natAbs (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 := by
  rw [Int.natCast_natAbs, sq_abs]

private theorem binary_norm_mul {A B : ℕ} (hA : BinaryNorm A) (hB : BinaryNorm B) :
    BinaryNorm (A*B) := by
  obtain ⟨a,b,rfl⟩ := hA
  obtain ⟨c,d,rfl⟩ := hB
  let w : ℤ := (a : ℤ)*c - 2*(b : ℤ)*d
  refine ⟨w.natAbs,a*d+b*c,?_⟩
  have he : (((a^2+2*b^2)*(c^2+2*d^2) : ℕ) : ℤ) =
      ((w.natAbs^2+2*(a*d+b*c)^2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    dsimp [w]
    ring
  exact_mod_cast he

private theorem sq_mod_two (a : ℕ) : a^2 % 2 = a % 2 := by
  have h := (Nat.mod_modEq a 2).pow 2
  change (a%2)^2%2 = a^2%2 at h
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha | ha <;> simp [ha] at h ⊢ <;> omega

private theorem norm_half {n : ℕ} (hN : BinaryNorm (2*n)) : BinaryNorm n := by
  obtain ⟨a,b,h⟩ := hN
  have ha : a % 2 = 0 := by
    rw [← sq_mod_two a]
    omega
  let k := a/2
  have hk : a = 2*k := by dsimp [k]; omega
  refine ⟨b,k,?_⟩
  rw [hk] at h
  nlinarith

private theorem odd_four_squares {m : ℕ} (hm : m % 2 = 1) :
    ∃ a b u v : ℕ, a % 2 = 1 ∧ b % 2 = 0 ∧ u % 2 = v % 2 ∧
      a^2+b^2+u^2+v^2=m := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares m
  have hmod := ((((Nat.mod_modEq a 2).pow 2).add ((Nat.mod_modEq b 2).pow 2)).add
      ((Nat.mod_modEq c 2).pow 2)).add ((Nat.mod_modEq d 2).pow 2)
  change ((a%2)^2+(b%2)^2+(c%2)^2+(d%2)^2)%2 = (a^2+b^2+c^2+d^2)%2 at hmod
  rw [h,hm] at hmod
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha | ha <;>
    rcases (show b%2=0 ∨ b%2=1 by omega) with hb | hb <;>
    rcases (show c%2=0 ∨ c%2=1 by omega) with hc | hc <;>
    rcases (show d%2=0 ∨ d%2=1 by omega) with hd | hd <;>
    norm_num [ha,hb,hc,hd] at hmod
  · exact ⟨d,a,b,c,hd,ha,by omega,by omega⟩
  · exact ⟨c,a,b,d,hc,ha,by omega,by omega⟩
  · exact ⟨b,a,c,d,hb,ha,by omega,by omega⟩
  · exact ⟨b,a,c,d,hb,ha,by omega,by omega⟩
  · exact ⟨a,b,c,d,ha,hb,by omega,by omega⟩
  · exact ⟨a,b,c,d,ha,hb,by omega,by omega⟩
  · exact ⟨a,c,b,d,ha,hc,by omega,by omega⟩
  · exact ⟨a,d,b,c,ha,hd,by omega,by omega⟩

private theorem paired_squares (u v : ℕ) (h : u%2 = v%2) :
    ∃ H K : ℕ, u^2+v^2=2*H^2+2*K^2 ∧ (H=0 → u=0 ∧ v=0) := by
  wlog huv : u ≤ v generalizing u v
  · obtain ⟨H,K,hk,h0⟩ := this v u h.symm (by omega)
    exact ⟨H,K,by omega,fun hz => (h0 hz).symm⟩
  let H := (u+v)/2
  let K := (v-u)/2
  have hv : v = u+2*K := by dsimp [K]; omega
  have hH : H = u+K := by dsimp [H]; omega
  refine ⟨H,K,?_,?_⟩
  · rw [hv,hH]
    ring
  · intro hz
    omega

private theorem split_odd (m : ℕ) : m % 2 = 1 → 1 < m →
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ BinaryNorm A ∧ BinaryNorm B ∧ A+B=m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hm1
    by_cases hs : ∃ t : ℕ, m=t^2
    · obtain ⟨t,ht⟩ := hs
      have ht1 : 1 < t := by
        by_contra! hn
        interval_cases t <;> simp_all
      have htm : t < m := by
        nlinarith [Nat.mul_le_mul_left t (show 2 ≤ t by omega)]
      have hto : t%2=1 := by rw [ht,sq_mod_two] at hm; exact hm
      obtain ⟨A,B,hA,hB,hNA,hNB,hAB⟩ := ih t htm hto ht1
      let D := ((A : ℤ)-B).natAbs
      have hdiff : (A : ℤ)-B ≠ 0 := by omega
      have hD : 0 < D := by
        apply Nat.pos_of_ne_zero
        exact fun hz => hdiff (Int.natAbs_eq_zero.mp hz)
      have hE : m = D^2 + 4*(A*B) := by
        have he : (m : ℤ) = ((D^2 + 4*(A*B) : ℕ) : ℤ) := by
          push_cast
          rw [show (D : ℤ)^2 = ((A : ℤ)-B)^2 from sq_natAbs _]
          rw [show (m : ℤ) = (t : ℤ)^2 by exact_mod_cast ht]
          rw [show (t : ℤ) = (A : ℤ)+B by exact_mod_cast hAB.symm]
          ring
        exact_mod_cast he
      refine ⟨D^2,4*(A*B),by positivity,by positivity,⟨D,0,by ring⟩,
        binary_norm_mul ⟨2,0,by decide⟩ (binary_norm_mul hNA hNB),hE.symm⟩
    · obtain ⟨a,b,u,v,ha,hb,huv,hAB⟩ := odd_four_squares hm
      obtain ⟨H,K,hHK,h0⟩ := paired_squares u v huv
      have ha0 : 0 < a := by omega
      have hpositive : 0 < b^2+2*H^2 := by
        by_contra! hz
        have hb0 : b=0 := by nlinarith [Nat.le_mul_self b]
        have hH0 : H=0 := by nlinarith [Nat.le_mul_self H]
        obtain ⟨hu0,hv0⟩ := h0 hH0
        apply hs
        exact ⟨a,by simpa [hb0,hu0,hv0] using hAB.symm⟩
      refine ⟨a^2+2*K^2,b^2+2*H^2,by positivity,hpositive,⟨a,K,rfl⟩,⟨b,H,rfl⟩,?_⟩
      linarith

private theorem twice_triangle (k : ℕ) : 2*(k*(k+1)/2) = k*(k+1) := by
  have h := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
  omega

theorem OMA.solution : OMA.R_oeis_a290342_R2_H1_R1.H3 := by
  intro s hs hnot
  have hspos : 0 < s := by
    by_contra! hz
    have : s=0 := by omega
    simp [this] at hs
  obtain ⟨A,B,hA,hB,hNA,hNB,hAB⟩ := split_odd (2*s+1) (by omega) (by omega)
  have heven : A*B%2=0 := by
    rw [Nat.mul_mod]
    rcases (show A%2=0 ∨ A%2=1 by omega) with ha | ha
    · simp [ha]
    · have hb : B%2=0 := by omega
      simp [ha,hb]
  let n := A*B/2
  have hn : A*B = 2*n := by dsimp [n]; omega
  have hnpos : 0 < n := by
    have hprod : 0 < A*B := by positivity
    omega
  have hN : BinaryNorm n := norm_half (hn ▸ binary_norm_mul hNA hNB)
  obtain ⟨x,y,hxy⟩ := hN
  let r := min A B
  have hrs : r ≤ s := by
    have h1 : r ≤ A := min_le_left _ _
    have h2 : r ≤ B := min_le_right _ _
    omega
  let z := s-r
  have hsz : s=z+r := by dsimp [z]; omega
  have hprod : A*B = r*(2*s+1-r) := by
    rcases le_total A B with h | h
    · rw [show r=A from min_eq_left h]
      congr 1
      omega
    · rw [show r=B from min_eq_right h, mul_comm A B]
      congr 1
      omega
  have hB' : 2*s+1-r = s+z+1 := by omega
  have heq2 : 2*n+z*(z+1)=s*(s+1) := by
    rw [← hn,hprod,hB',hsz]
    ring
  have heq : n+z*(z+1)/2 = s*(s+1)/2 := by
    linarith [twice_triangle z,twice_triangle s]
  have hz : 0 < z := by
    by_contra! hz
    have hz0 : z=0 := by omega
    simp [hz0] at heq
    exact hnot ⟨x,y,heq.symm.trans hxy⟩
  exact ⟨x,y,z,hz,by omega,by rwa [← hxy]⟩




