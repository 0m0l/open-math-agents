import OMAReductions.R_arxiv_2609_05358_R1_H2_R1_H2_R1

open OMA.S_arxiv_2609_05358

-- Zero recurrence from main, reductions/arxiv-2609.05358.R1.H2.R1.H2.R1.lean (Apache-2.0).
private theorem grundy_zero (S : Finset ℕ) (x : ℕ) :
    grundy S x = 0 ↔ ∀ s ∈ S, 0 < s → s ≤ x → grundy S (x - s) ≠ 0 := by
  rw [grundy, mex, Nat.find_eq_zero]
  constructor
  · intro h s hs hs0 hsx h0
    exact h (Finset.mem_image.mpr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hs0, hsx⟩⟩,
      Finset.mem_attach _ _, h0⟩)
  · intro h hmem
    obtain ⟨⟨s, hs⟩, -, h0⟩ := Finset.mem_image.mp hmem
    obtain ⟨hsS, hs0, hsx⟩ := Finset.mem_filter.mp hs
    exact h s hsS hs0 hsx h0


private theorem move_nonzero {a b c x s : ℕ} (hs : s ∈ ({a,b,c} : Finset ℕ))
    (hp : 0 < s) (hz : grundy {a,b,c} x = 0) : grundy {a,b,c} (x+s) ≠ 0 := by
  intro h
  exact (grundy_zero _ _).mp h s hs hp (by omega) (by simpa using hz)

private theorem advance {a b c x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hz : grundy {a,b,c} x = 0)
    (hw : c ≤ x+a+b → grundy {a,b,c} (x+a+b-c) ≠ 0) :
    grundy {a,b,c} (x+a+b) = 0 := by
  rw [grundy_zero]
  intro s hs _ hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · rw [show x+s+b-s=x+b by omega]
    exact move_nonzero (by simp) hb hz
  · rw [Nat.add_sub_cancel]
    exact move_nonzero (by simp) ha hz
  · exact hw hl

/-- On a period, send a zero at z to the zero at z+a+b or z+a+b-c.
The two possible sources of any image differ by the move c, so the map is injective.
Surjectivity gives the corresponding rule for predecessors. -/
private theorem reverse_pair {a b c p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (per : ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) (x : ℕ)
    (hx : grundy {a,b,c} (x+a+b) = 0) :
    grundy {a,b,c} x = 0 ∨ grundy {a,b,c} (x+c) = 0 := by
  classical
  let S : Finset ℕ := {a,b,c}
  let : NeZero p := ⟨by omega⟩
  let P := fun z : ZMod p => grundy S z.val = 0
  have shift (j t : ℕ) : grundy S (t+j*p) = grundy S t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  have tr (t : ℕ) : P (t : ZMod p) ↔ grundy S t = 0 := by
    change grundy S (t : ZMod p).val = 0 ↔ _
    rw [ZMod.val_natCast]
    have e := shift (t/p) (t%p)
    rw [Nat.mul_comm (t/p) p, Nat.mod_add_div] at e
    rw [← e]
  have edge (z : ZMod p) (hz : P z) : ¬P (z+c) := by
    have h := move_nonzero (s := c) (a := a) (b := b) (c := c) (by simp) hc hz
    have he : ((z.val+c : ℕ) : ZMod p) = z+c := by simp
    rw [← he, tr]
    exact h
  let n : ZMod p := (a : ZMod p)+b
  have go (z : ZMod p) (hz : P z) : P (z+n) ∨ P (z+n-c) := by
    by_contra! hn
    let t := z.val + c*p
    have ht : c ≤ t := by
      have := Nat.le_mul_of_pos_right c hp
      dsimp [t]
      omega
    have htcast : (t : ZMod p) = z := by simp [t]
    have hstart := (tr t).mp (htcast ▸ hz)
    have hcast : ((t+a+b : ℕ) : ZMod p) = z+n := by simp [n, htcast, add_assoc]
    have dcast : ((t+a+b-c : ℕ) : ZMod p) = z+n-c := by
      rw [Nat.cast_sub (by omega), hcast]
    have bad := advance ha hb hstart (fun _ hw => hn.2 (dcast ▸ (tr _).mpr hw))
    exact hn.1 (hcast ▸ (tr _).mpr bad)
  let A := {z : ZMod p // P z}
  let f (u : A) : A :=
    if h : P (u.val+n) then ⟨u.val+n,h⟩ else ⟨u.val+n-c,(go _ u.property).resolve_left h⟩
  have inj : Function.Injective f := by
    intro u v eqv
    have e := congrArg Subtype.val eqv
    dsimp only [f] at e
    split_ifs at e with hu hv hv
    · apply Subtype.ext
      linear_combination e
    · have h : v.val = u.val+c := by linear_combination -e
      exact (edge _ u.property (h ▸ v.property)).elim
    · have h : u.val = v.val+c := by linear_combination e
      exact (edge _ v.property (h ▸ u.property)).elim
    · apply Subtype.ext
      linear_combination e
  have hx' := (tr (x+a+b)).mpr hx
  have hxc : ((x+a+b : ℕ) : ZMod p) = (x : ZMod p)+n := by simp [n, add_assoc]
  obtain ⟨u,hu⟩ := (Finite.surjective_of_injective inj) (⟨_,hxc ▸ hx'⟩ : A)
  have e := congrArg Subtype.val hu
  dsimp only [f] at e
  split_ifs at e with h
  · left
    apply (tr x).mp
    have eqx : u.val = x := by linear_combination e
    exact eqx ▸ u.property
  · right
    apply (tr (x+c)).mp
    have eqx : u.val = ((x+c : ℕ) : ZMod p) := by push_cast; linear_combination e
    exact eqx ▸ u.property

private theorem residue_step {n x s : ℕ} (hs : s ≤ x) (hsn : s < n) :
    (x-s)%n + s = x%n ∨ (x-s)%n + s = x%n+n := by
  have hrem := Nat.mod_lt (x-s) (by omega : 0 < n)
  have e : x%n = ((x-s)%n + s)%n := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hs]
  by_cases h : (x-s)%n+s < n
  · rw [Nat.mod_eq_of_lt h] at e
    exact Or.inl e.symm
  · rw [Nat.mod_eq_sub_mod (show n ≤ (x-s)%n+s by omega), Nat.mod_eq_of_lt (show (x-s)%n+s-n < n by omega)] at e
    omega

private theorem small_prefix {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a)
    (x : ℕ) (hx : x < c) : grundy {a,b,c} x = 0 ↔ x%(a+b) < a := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [grundy_zero]
    constructor
    · intro hn
      by_contra! ht
      have hlt := Nat.mod_lt x (by omega : 0 < a+b)
      have hle := Nat.mod_le x (a+b)
      by_cases u : x%(a+b) < 2*a
      · have hs : a ≤ x := by omega
        have eqn := residue_step (n := a+b) hs (by omega)
        have mlt := Nat.mod_lt (x-a) (by omega : 0 < a+b)
        exact hn a (by simp) ha hs ((ih (x-a) (by omega) (by omega)).mpr (by omega))
      · have hs : b ≤ x := by omega
        have eqn := residue_step (n := a+b) hs (by omega)
        have mlt := Nat.mod_lt (x-b) (by omega : 0 < a+b)
        exact hn b (by simp) (by omega) hs ((ih (x-b) (by omega) (by omega)).mpr (by omega))
    · intro ht s hmem hs hsx hz
      have hr := (ih (x-s) (by omega) (by omega)).mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · have e := residue_step (n := s+b) hsx (by omega)
        omega
      · have e := residue_step (n := a+s) hsx (by omega)
        omega
      · omega


/-- Write c = (k+1)n+r with n = a+b. At y = kn+b-1, the position y+n
has value zero, whereas y and y+c both have nonzero values. The zero below y+c
is obtained by advancing the zero at c-1 through k blocks of length n. -/
private theorem small_no_period {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hb : b ≤ 2*a) (hang : 0 < c%(a+b) ∧ c%(a+b) < b-a)
    (p : ℕ) (hp : 0 < p) (per : ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) : False := by
  let n := a+b
  let r := c%n
  have hn : n = a+b := rfl
  have hr : 0 < r ∧ r < b-a := hang
  let k := c/n-1
  have dec : c = k*n+n+r := by
    have hdecomp := Nat.div_add_mod c n
    have hpos : 0 < c/n := by
      by_contra! h
      have hz : c/n = 0 := Nat.eq_zero_of_le_zero h
      rw [hz, Nat.mul_zero, Nat.zero_add] at hdecomp
      change r = c at hdecomp
      omega
    have e : c/n = k+1 := by dsimp [k]; omega
    rw [Nat.mul_comm n _, e, Nat.succ_mul] at hdecomp
    exact hdecomp.symm
  let y := k*n+(b-1)
  let x := y+a+b
  have hy : y = k*n+(b-1) := rfl
  have hx : x = y+a+b := rfl
  have pref := small_prefix (c := c) ha hab hb
  have remn (i t : ℕ) (ht : t < n) : (i*n+t)%n = t := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt ht]
  have y_nonzero : grundy {a,b,c} y ≠ 0 := by
    intro h
    have m := (pref y (by omega)).mp h
    change y%n < a at m
    rw [hy, remn _ _ (by omega)] at m
    omega
  have xzero : grundy {a,b,c} x = 0 := by
    rw [grundy_zero]
    intro s hs _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hh|hh|hh
    · rw [hh]
      let t := b-a-1-r
      have ht : t < a := by dsimp [t]; omega
      have zt := (pref t (by omega)).mpr (lt_of_le_of_lt (Nat.mod_le _ _) ht)
      rw [show x-a=t+c by dsimp [t]; omega]
      exact move_nonzero (by simp) (by omega) zt
    · rw [hh]
      intro h
      have m := (pref (x-b) (by omega)).mp h
      change (x-b)%n < a at m
      rw [show x-b=k*n+(n-1) by omega, remn _ _ (by omega)] at m
      omega
    · rw [hh]
      intro h
      have m := (pref (x-c) (by omega)).mp h
      rw [Nat.mod_eq_of_lt (by omega)] at m
      omega
  have grow (j : ℕ) (hj : j ≤ k) : grundy {a,b,c} (c-1+j*n) = 0 := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      apply (pref _ (by omega)).mpr
      change (c-1)%n < a
      rw [show c-1=(k+1)*n+(r-1) by rw [Nat.succ_mul]; omega, remn _ _ (by omega)]
      omega
    | succ j ih =>
      have hmul := Nat.mul_le_mul_right n hj
      rw [Nat.succ_mul] at hmul ⊢
      rw [show c-1+(j*n+n)=c-1+j*n+a+b by omega]
      apply advance ha (by omega) (ih (by omega))
      intro hl h
      have m := (pref (c-1+j*n+a+b-c) (by omega)).mp h
      change (c-1+j*n+a+b-c)%n < a at m
      rw [show c-1+j*n+a+b-c=j*n+(n-1) by omega, remn _ _ (by omega)] at m
      omega
  have tail_nonzero : grundy {a,b,c} (y+c) ≠ 0 := by
    rw [show y+c=(c-1+k*n)+b by omega]
    exact move_nonzero (by simp) (by omega) (grow k le_rfl)
  exact (reverse_pair ha (by omega) (by omega) hp per y xzero).elim y_nonzero tail_nonzero

theorem OMA.solution : OMA.R_arxiv_2609_05358_R1_H2_R1_H2_R1.H1 := by
  intro a b c ha hab hbc _ _ hb _ hang _ hper
  obtain ⟨p,hp,per⟩ := hper
  exact (small_no_period (by omega) hab hbc hb hang p hp per).elim
