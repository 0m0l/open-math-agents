import OMAReductions.R_mo_282159_R1

/-!
A finite obstruction and the two neighborhoods of signed gap one.

Source: Ilya Bogdanov, MathOverflow 282159, and the dyadic split
by @ordinarybob (PR #141139). The two-coordinate equations were also
recorded in the parent notes by @AscentSB and @theopavlove.
Credit: @a458312.

Suppose y is congruent to x+1 at the precision K used below.
If x starts even, x_j gains a factor of two at every binary threshold,
in addition to the 2-part of j. If y starts even instead, m*y_(m+1)
starts at a square and has square increments modulo K. H1 isolates
the latter arithmetic problem. H2 tests the remaining gaps in a
finite ring for each horizon. The interchange of the two coordinates
halves the range of gaps. All off-class transitions in H2 are congruences,
so they require neither large integer iterates nor division in the ring.
-/

namespace OMA.R_mo_282159_R1_H2_R2

/-- The extra factor two is retained in the scaled square-increment problem. -/
def H1 : Prop :=
  ∀ (n e a : ℕ) (z : ℕ → ℕ), 0 < n →
    z 1 ≡ (2*a)^2 [MOD (2^Nat.clog 2 (n+1))^2 * 32] →
    (∀ j : ℕ, 0 < j → j < n →
      (j+1)*z (j+1) ≡ j*z j + z j ^ 2 [MOD (2^Nat.clog 2 (n+1))^2 * 32]) →
    2^e ∣ n+1 → 2^(e+1) ∣ n*z n

/-- A bounded residue table at each n, away from both square regimes.
The factor 2^n covers all the powers of two in (n-1)!. -/
def H2 : Prop :=
  ∀ n e : ℕ, 0 < n → 2^e ∣ n →
    let w := 2^Nat.clog 2 n
    let k := w^2 * 32
    let m := k * 2^n
    ∀ d : ℕ, 2*d ≤ m → ¬ w ∣ d → ¬ d ≡ 1 [MOD k] → ¬ d+1 ≡ 0 [MOD k] →
    ∀ u : Fin (n+1) → Fin m,
      (∀ j : ℕ, 0 < j → ∀ h : j < n,
        let a := (u ⟨j, by omega⟩).val
        j*(u ⟨j+1, by omega⟩).val ≡ a*(a+j+d) [MOD m]) →
      let b := (u ⟨n, by omega⟩).val
      2^e ∣ b*(b+d)

lemma modulus {n t : ℕ} (ht : 2^t ≤ n) :
    2^(t+1) ∣ (2^Nat.clog 2 n)^2 * 32 := by
  have high := Nat.le_pow_clog (by decide : 1 < 2) n
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ht.trans high)
  rw [show (32:ℕ)=2^5 by decide, ← pow_mul, ← pow_add]
  exact pow_dvd_pow 2 (by omega)

lemma threshold {l x y j n : ℕ} (high : j+1 ≤ n) (edge : j+1 = 2^l)
    (div : 2^l ∣ x) (eq : y ≡ x+1 [MOD (2^Nat.clog 2 n)^2 * 32]) :
    2^(l+1+l) ∣ x*(j+y) := by
  have res : j+y ≡ x+2^l [MOD 2^(l+1)] := by
    rw [← edge, show x+(j+1)=j+(x+1) by ring]
    exact (eq.of_dvd (modulus (edge ▸ high))).add_left _
  obtain ⟨u, rfl⟩ := div
  rw [pow_add _ (l+1) l, mul_comm, mul_assoc]
  apply Nat.mul_dvd_mul (dvd_refl _)
  have both : 2^(l+1) ∣ u*(2^l*u+2^l) := by
    rw [pow_succ]
    obtain ⟨w, hw⟩ := Nat.two_dvd_mul_add_one u
    exact ⟨w, by rw [mul_assoc, ← hw]; ring⟩
  exact ((res.mul_left u).dvd_iff (dvd_refl _)).mpr both

lemma lower (n : ℕ) (x y : ℕ → ℕ) (seed : 2 ∣ x 1)
    (eq : ∀ i, y i ≡ x i+1 [MOD (2^Nat.clog 2 n)^2 * 32])
    (law : ∀ j : ℕ, 0 < j → j < n → j*x (j+1)=x j*(j+y j)) :
    ∀ i : ℕ, 0 < i → i ≤ n → ∀ l a : ℕ, 2^l ≤ i → 2^a ∣ i →
      2^(l+1+a) ∣ x i := by
  intro i pos
  induction i, pos using Nat.le_induction with
  | base =>
    intro _ l a hl ha
    have h := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) ha
    have bl := Nat.lt_two_pow_self (n:=l)
    have ba := Nat.lt_two_pow_self (n:=a)
    rw [show l=0 by omega, show a=0 by omega]
    exact seed
  | succ j jp ih =>
    intro hn l a hl ha
    have al := Nat.le_of_dvd (by omega : 0 < j+1) ha
    obtain ⟨r,o,odd,ho⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
    have rd : 2^r ∣ j := ⟨o, ho⟩
    have prove : 2^(l+1+a)*2^r ∣ x j*(j+y j) := by
      by_cases boundary : j+1 = 2^l
      · cases l with
        | zero => simp at boundary; omega
        | succ k =>
          have so : Odd j := ⟨2^k-1, by rw [pow_succ] at boundary; omega⟩
          have r0 : r=0 := by
            by_contra! h
            have hh := (dvd_pow_self 2 h).trans rd
            rw [Nat.odd_iff] at so
            rw [Nat.dvd_iff_mod_eq_zero] at hh
            omega
          rw [r0, pow_zero, mul_one]
          have low : 2^k ≤ j := by rw [pow_succ] at boundary; omega
          have step := ih (by omega) k 0 low (by simp)
          have ale := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (al.trans boundary.le)
          exact (pow_dvd_pow 2 (by omega : k+1+1+a ≤ k+1+1+(k+1))).trans
            (threshold hn boundary step (eq j))
      have xj := ih (by omega) l r (by omega) rd
      have xa : 2^a ∣ x j := by
        cases a with
        | zero => simp
        | succ b =>
          rw [pow_succ] at al
          exact (pow_dvd_pow 2 (by omega : b+1 ≤ b+1+r)).trans (ih (by omega) b r (by omega) rd)
      have job : 2^a ∣ j+y j := by
        have sub := (pow_dvd_pow 2 (Nat.le_succ a)).trans (modulus (al.trans hn))
        have h := ((eq j).of_dvd sub).add_left j
        refine (h.dvd_iff (dvd_refl _)).mpr ?_
        rw [show j+(x j+1)=x j+(j+1) by ring]
        exact Nat.dvd_add xa ha
      rw [← pow_add, show l+1+a+r=l+1+r+a by omega, pow_add _ (l+1+r) a]
      exact Nat.mul_dvd_mul xj job
    rw [← law j jp hn, ho, mul_assoc, mul_comm (2^(l+1+a))] at prove
    have red := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^r) prove
    rw [← ho] at red
    exact (odd.coprime_two_left.pow_left _).dvd_of_dvd_mul_left red

lemma near_one (sq : H1) (n e : ℕ) (x y : ℕ → ℕ) (pos : 0 < n) (div : 2^e ∣ n)
    (eq : ∀ i, y i ≡ x i+1 [MOD (2^Nat.clog 2 n)^2 * 32])
    (law : ∀ j : ℕ, 0 < j → j < n → j*x (j+1)=x j*(j+y j))
    (other : ∀ j : ℕ, 0 < j → j < n → j*y (j+1)=y j*(j+x j)) :
    2^(e+1) ∣ x n*y n := by
  have parity : ∀ i, 2 ∣ x i ∨ 2 ∣ y i := by
    intro i
    have d : 2 ∣ (2^Nat.clog 2 n)^2*32 := dvd_mul_of_dvd_right (by decide) _
    have h := (eq i).of_dvd d
    unfold Nat.ModEq at h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    omega
  by_cases even : 2 ∣ x 1
  · have h := lower n x y even eq law n pos le_rfl 0 e (by simpa) div
    exact dvd_mul_of_dvd_left (by rw [show e+1=0+1+e by omega]; exact h) _
  by_cases zero : e=0
  · rw [zero,zero_add,pow_one]
    exact (parity n).elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have dn := (dvd_pow_self 2 zero).trans div
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.dvd_iff_mod_eq_zero] at dn
  have mp : 0 < m := by omega
  have mo : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨a, ha⟩ := (parity 1).resolve_left even
  let z := fun j => y (j+1)
  have first : z 1 ≡ (2*a)^2 [MOD (2^Nat.clog 2 (m+1))^2*32] := by
    have start := other 1 (by decide) (by omega)
    rw [one_mul, add_comm 1 (x 1)] at start
    have h := ((eq 1).symm.mul_left (y 1))
    have h' := Nat.ModEq.trans (show y (1+1) ≡ y 1*(x 1+1) [MOD (2^Nat.clog 2 (m+1))^2*32]
      from start ▸ Nat.ModEq.rfl) h
    rw [← ha, pow_two (y 1)]
    exact h'
  have move : ∀ j : ℕ, 0 < j → j < m →
      (j+1)*z (j+1) ≡ j*z j + z j ^ 2 [MOD (2^Nat.clog 2 (m+1))^2*32] := by
    intro j _ lt
    dsimp [z]
    rw [other (j+1) (by omega) (by omega),
      show j+1+x (j+1)=j+(x (j+1)+1) by ring,
      show j*y (j+1)+y (j+1)^2=y (j+1)*(j+y (j+1)) by ring]
    exact ((eq (j+1)).symm.add_left j).mul_left _
  have final := sq m e a z mp first move div
  have dy := (mo.coprime_two_left.pow_left _).dvd_of_dvd_mul_left final
  exact dvd_mul_of_dvd_right dy _

lemma finite_table (table : H2) (n e d : ℕ) (x y : ℕ → ℕ)
    (pos : 0 < n) (div : 2^e ∣ n)
    (law : ∀ j : ℕ, 0 < j → j < n → j*x (j+1)=x j*(j+y j))
    (gap : ∀ i, y i ≡ x i+d [MOD (2^Nat.clog 2 n)^2 * 32 * 2^n])
    (small : 2*d ≤ (2^Nat.clog 2 n)^2 * 32 * 2^n) (nz : ¬2^Nat.clog 2 n ∣ d)
    (plus : ¬ d ≡ 1 [MOD (2^Nat.clog 2 n)^2*32])
    (minus : ¬ d+1 ≡ 0 [MOD (2^Nat.clog 2 n)^2*32]) : 2^e ∣ x n*y n := by
  let k := (2^Nat.clog 2 n)^2*32
  let m := k * 2^n
  have mp : 0 < m := by unfold m k; positivity
  let u : Fin (n+1) → Fin m := fun i => ⟨x i.val % m, Nat.mod_lt _ mp⟩
  have red : ∀ j (h : j < n+1), (u ⟨j,h⟩).val ≡ x j [MOD m] := by
    intro j hj
    simp [Nat.ModEq,u]
  have step : ∀ j : ℕ, 0 < j → ∀ h : j < n,
      let a := (u ⟨j, by omega⟩).val
      j*(u ⟨j+1, by omega⟩).val ≡ a*(a+j+d) [MOD m] := by
    intro j jp h
    dsimp only
    have before := red j (by omega)
    have after := (red (j+1) (by omega)).mul_left j
    rw [law j jp h] at after
    refine after.trans (before.symm.mul ?_)
    have rhs := (gap j).trans (before.symm.add_right d)
    rw [show (u ⟨j, by omega⟩).val + j + d = j+((u ⟨j, by omega⟩).val+d) by ring]
    exact rhs.add_left j
  have result := table n e pos div d small nz plus minus u step
  have rn := red n (by omega)
  have last := rn.mul ((rn.add_right d).trans (gap n).symm)
  have el : e ≤ n := (Nat.lt_two_pow_self (n:=e)).le.trans (Nat.le_of_dvd pos div)
  have de : 2^e ∣ m := dvd_mul_of_dvd_right (pow_dvd_pow 2 el) _
  exact (last.dvd_iff de).mp result

lemma small_gap (sq : H1) (table : H2) (n e d : ℕ) (x y : ℕ → ℕ)
    (pos : 0 < n) (div : 2^e ∣ n)
    (law : ∀ j : ℕ, 0 < j → j < n → j*x (j+1)=x j*(j+y j))
    (other : ∀ j : ℕ, 0 < j → j < n → j*y (j+1)=y j*(j+x j))
    (gap : ∀ i, y i ≡ x i+d [MOD (2^Nat.clog 2 n)^2 * 32 * 2^n])
    (small : 2*d ≤ (2^Nat.clog 2 n)^2 * 32 * 2^n) (nz : ¬2^Nat.clog 2 n ∣ d) :
    2^e ∣ x n*y n := by
  let k := (2^Nat.clog 2 n)^2 * 32
  have g : ∀ i, y i ≡ x i+d [MOD k] := fun i => (gap i).of_dvd (dvd_mul_right _ _)
  have succ := pow_dvd_pow 2 (Nat.le_succ e)
  by_cases plus : d ≡ 1 [MOD k]
  · exact succ.trans (near_one sq n e x y pos div
      (fun i => (g i).trans (plus.add_left _)) law other)
  by_cases minus : d+1 ≡ 0 [MOD k]
  · have rev : ∀ i, x i ≡ y i+1 [MOD k] := by
      intro i
      symm
      refine ((g i).add_right 1).trans ?_
      rw [add_assoc]
      simpa only [add_zero] using minus.add_left (x i)
    rw [mul_comm]
    exact succ.trans (near_one sq n e y x pos div rev other law)
  exact finite_table table n e d x y pos div law gap small nz plus minus

theorem main : H1 → H2 → OMA.R_mo_282159_R1.H2 := by
  intro sq table offset x n e _ pos history outside div
  let y := fun i => x i+offset
  let w := 2^Nat.clog 2 n
  let m := w^2 * 32 * 2^n
  have mp : 0 < m := by unfold m w; positivity
  have wm : w ∣ m := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have gap0 : ¬ w ∣ offset :=
    fun h => (Nat.not_lt.mpr (Nat.le_pow_clog (by decide) n)) (outside _ h)
  let d := offset % m
  have md : offset ≡ d [MOD m] := by simp [Nat.ModEq, d]
  have nd : ¬ w ∣ d := fun h => gap0 ((md.dvd_iff wm).mpr h)
  have law : ∀ j : ℕ, 0 < j → j < n → j*x (j+1)=x j*(j+y j) := by
    intro j hj h
    rw [history j hj h]
    dsimp [y]
    ring
  have other : ∀ j : ℕ, 0 < j → j < n → j*y (j+1)=y j*(j+x j) := by
    intro j hj h
    dsimp [y]
    rw [mul_add, history j hj h]
    ring
  by_cases small : 2*d ≤ m
  · exact small_gap sq table n e d x y pos div law other
      (fun i => md.add_left (x i)) small nd
  have dm : d < m := Nat.mod_lt _ mp
  have rev : ∀ i, x i ≡ y i+(m-d) [MOD m] := by
    intro i
    symm
    refine ((md.add_left (x i)).add_right (m-d)).trans ?_
    rw [add_assoc, Nat.add_sub_of_le dm.le]
    simp [Nat.ModEq]
  have nz : ¬ w ∣ m-d := by
    intro h
    have := Nat.dvd_sub wm h
    rw [Nat.sub_sub_self dm.le] at this
    exact nd this
  rw [mul_comm]
  exact small_gap sq table n e (m-d) y x pos div other law rev (by change 2*(m-d) ≤ m; omega) nz

end OMA.R_mo_282159_R1_H2_R2
