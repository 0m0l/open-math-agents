import OMAStatements.S_mo_404618

/-!
A rigorously checked escape criterion and a lower bound for return times.
Credit: @Aranduil. The diagonal-band approach is motivated by the desk work of
@Chihiro-g and @alinamuliak. This argument uses a separate certificate of
the transient and a moving bit tape, independent of the crossing route #241832.

For noninteracting starts both ants follow translated copies of a common path.
The tape checker does 10296 steps, cuts 49 columns, then checks 104 steps
and a cut of two columns which restores the local tape, coordinates and heading.
In particular, for a horizontal gap x ≥ 55, the first return is after 52*x+7436
steps regardless of the vertical gap. All offsets outside the two regions in
H1 and H2 are excluded without a time bound.
-/

namespace OMA.R_mo_404618_R2
open OMA.S_mo_404618 Function

lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

lemma position_sum (p q : Cell) (t : ℕ) (h : Returns p q t) (u : ℕ) :
    let a := step^[u] (initial p q)
    let b := step^[u%t] (initial p q)
    a.first.position.1 + a.second.position.1 =
      b.first.position.1 + b.second.position.1 := by
  let swap := fun s : Configuration => (⟨s.black,s.second,s.first⟩ : Configuration)
  have hc : Function.Commute step swap := by
    intro s
    have hh : toggle (toggle s.black s.second.position) s.first.position =
        toggle (toggle s.black s.first.position) s.second.position := by
      ext z
      simp only [toggle_mem]
      split_ifs <;> simp
    simp [step,swap,hh]
  let s := initial p q
  have ext (x y : Configuration) (hb : x.black=y.black) (h₁ : x.first=y.first)
      (h₂ : x.second=y.second) : x=y := by cases x; cases y; simp_all only
  have he : step^[t] s = s ∨ step^[t] s = swap s := by
    change (step^[t] s).black = s.black ∧ _ at h
    obtain ⟨hb,hf⟩ := h
    change (step^[t] s).first=s.first ∧ (step^[t] s).second=s.second ∨
      (step^[t] s).first=s.second ∧ (step^[t] s).second=s.first at hf
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (ext _ _ hb h₁ h₂)
    · exact Or.inr (ext _ _ hb h₁ h₂)
  let f := fun a : Configuration => a.first.position.1 + a.second.position.1
  have one (n : ℕ) : f (step^[n+t] s) = f (step^[n] s) := by
    rw [iterate_add_apply]
    rcases he with e|e
    · rw [e]
    · rw [e,hc.iterate_left n s]; exact add_comm _ _
  have aux (n m : ℕ) : f (step^[n+t*m] s) = f (step^[n] s) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, one, ih]
  change f (step^[u] s) = f (step^[u%t] s)
  simpa only [Nat.mod_add_div] using aux (u%t) (u/t)

/- Separated ants are governed by a common bit tape. Its column i is
    29 minus the horizontal displacement. Its row j is 48 minus x-y.
    A cut w discards the first w columns, which are never read again. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem escape (p q : Cell) (N : ℕ)
    (sep : ∀ i j u v : ℕ,
      i ≤ 54 + 2*N → u ≤ 54 + 2*N →
      j < 83 → (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76) →
      v < 83 → (u ≤ 48 ∧ u ≤ v+3 ∧ v ≤ u+41 ∨ 49 ≤ u ∧ 66 ≤ v ∧ v ≤ 76) →
      q.1 - p.1 = (u:ℤ) - i → q.1 - p.1 - (q.2-p.2) ≠ (v:ℤ) - j)
    (T : ℕ) (ht : 0 < T) (hr : Returns p q T) (hu : T ≤ 10296 + 104*N) : False := by
  let good := fun (i j : ℕ) => j < 83 ∧ (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76)
  let turn := fun (B i j d : ℕ) =>
    (d + (if B.testBit (83*i+j) then 3 else 1)) % 4
  let nextI := fun (i e : ℕ) => if e=1 then i-1 else if e=3 then i+1 else i
  let nextJ := fun (j e : ℕ) => if e=1 ∨ e=2 then j-1 else j+1
  let safe := fun (i j e : ℕ) => (e≠1 ∨ 0 < i) ∧ ((e≠1 ∧ e≠2) ∨ 0 < j)
  let change := fun (B i j : ℕ) => B ^^^ (1 <<< (83*i+j))
  let cap := fun (w : ℕ) => if w=0 then 52 else 5
  let run := fun (w n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
      (fun _ g B i j d =>
        let e := turn B i j d
        decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j e) &&
          g (change B i j) (nextI i e) (nextJ j e) e) n
  let tape := 0x330000000000000000000728000000000000000000afc00000000000000000197c0000000000000000
  let ready := fun (cut B i j d : ℕ) =>
    decide (B >>> (83*cut) = tape) && decide (i = cut+2) && decide (j = 72) && decide (d = 0)

  let cell := fun (z : Cell) (i j : ℕ) =>
    ((z.1 + 29 - i, z.2 - 19 - i + j) : Cell)
  let face := fun (d : ℕ) => if d=0 then ((0,1) : Cell) else if d=1 then (1,0)
    else if d=2 then (0,-1) else (-1,0)
  let agree := fun (s : Configuration) (B w : ℕ) =>
    ∀ i j : ℕ, w+i ≤ 54+2*N → good (w+i) j →
      (cell p (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true) ∧
      (cell q (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
  let matchAt := fun (s : Configuration) (w B i j d : ℕ) =>
    agree s B w ∧ s.first = ⟨cell p (w+i) j, face d⟩ ∧
    s.second = ⟨cell q (w+i) j, face d⟩ ∧ d < 4
  have apart (i j u v : ℕ) (hli : i ≤ 54+2*N) (hlv : u ≤ 54+2*N) (hi : good i j) (hu : good u v) :
      cell p i j ≠ cell q u v := by
    intro h
    simp only [cell, Prod.mk.injEq] at h
    exact sep i j u v hli hlv hi.1 hi.2 hu.1 hu.2 (by omega) (by omega)
  have inj (z : Cell) (w i j u v : ℕ) (hi : good (w+i) j) (hu : good (w+u) v) :
      cell z (w+i) j = cell z (w+u) v ↔ 83*i+j = 83*u+v := by
    simp only [cell, Prod.mk.injEq]
    have := hi.1
    have := hu.1
    omega
  have changeBit (B i j u v : ℕ) :
      (change B i j).testBit (83*u+v) = true ↔
      if 83*i+j=83*u+v then ¬ B.testBit (83*u+v) = true else B.testBit (83*u+v) = true := by
    simp only [change, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split <;> rename_i hh <;> simp [hh]
  have update (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) :
      agree (step s) (change B i j) w := by
    intro u v hv hu
    have ha := apart _ _ _ _ hi hv hg hu
    have hb := (apart _ _ _ _ hv hi hu hg).symm
    obtain ⟨hp,hq⟩ := hs.1 u v hv hu
    simp only [step, hs.2.1, hs.2.2.1, toggle_mem, if_neg ha, if_neg hb,
      inj _ w i j u v hg hu, hp, hq, changeBit]
    exact ⟨trivial,trivial⟩

  have move (s : Configuration) (w B i j d : ℕ) (z : Cell)
      (hs : cell z (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
      (hd : d < 4) (he : safe i j (turn B i j d)) :
      moveAnt s.black ⟨cell z (w+i) j, face d⟩ =
        ⟨cell z (w+nextI i (turn B i j d)) (nextJ j (turn B i j d)), face (turn B i j d)⟩ := by
    have aux (e : ℕ) (h : e < 4) (he : safe i j e) :
        cell z (w+i) j + face e = cell z (w+nextI i e) (nextJ j e) := by
      interval_cases e <;> norm_num [cell, face, safe, nextI, nextJ] at he ⊢ <;>
        omega
    let e := turn B i j d
    have hdir : (if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)) = face e := by
      simp only [hs]
      unfold e turn
      interval_cases d <;> split <;> norm_num [face]
    have haux := aux e (Nat.mod_lt _ (by decide)) he
    let v := if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)
    change (⟨cell z (w+i) j + v, v⟩ : Ant) = _
    have hv : v = face e := hdir
    rw [hv,haux]
  have advance (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) (he : safe i j (turn B i j d)) :
      matchAt (step s) w (change B i j) (nextI i (turn B i j d))
        (nextJ j (turn B i j d)) (turn B i j d) := by
    obtain ⟨hp,hq⟩ := hs.1 i j hi hg
    refine ⟨update _ _ _ _ _ _ hs hi hg,?_,?_,Nat.mod_lt _ (by decide)⟩
    · change moveAnt s.black s.first = _
      rw [hs.2.1]
      exact move _ _ _ _ _ _ _ hp hs.2.2.2 he
    · change moveAnt s.black s.second = _
      rw [hs.2.2.1]
      exact move _ _ _ _ _ _ _ hq hs.2.2.2 he

  have cut (s : Configuration) (w B i j d m : ℕ) (hm : m ≤ i)
      (hs : matchAt s w B i j d) :
      matchAt s (w+m) (B >>> (83*m)) (i-m) j d := by
    refine ⟨?_,?_,?_,hs.2.2.2⟩
    · intro u v hv hu
      rw [add_assoc] at hu
      rw [Nat.testBit_shiftRight, add_assoc,
        show 83*m + (83*u+v) = 83*(m+u)+v by omega]
      exact hs.1 _ _ (by omega) hu
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.1
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.2.1
  let mass := fun s : Configuration => s.first.position.1+s.second.position.1
  have check (n w m B i j d : ℕ) (s : Configuration) (hs : matchAt s w B i j d)
      (hw : w + cap w ≤ 54+2*N) (h : run w n (ready m) B i j d = true) :
      matchAt (step^[n] s) (w+m) tape 2 72 0 ∧
        ∀ t < n, p.1+q.1+58-2*((w+cap w : ℕ) : ℤ) ≤ mass (step^[t] s) := by
    induction n generalizing s B i j d with
    | zero =>
      change ready m B i j d = true at h
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hB,hi⟩,hj⟩,hd⟩ := h
      have hh := cut s w B i j d m (by omega) hs
      rw [hB, show i-m=2 by omega, hj, hd] at hh
      exact ⟨hh,by simp⟩
    | succ n ih =>
      change (decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j (turn B i j d)) &&
        run w n (ready m) (change B i j) (nextI i (turn B i j d))
          (nextJ j (turn B i j d)) (turn B i j d)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      have hcap := h.1.1.1
      have hh := ih _ _ _ _ _ (advance _ _ _ _ _ _ hs (by omega) h.1.1.2 h.1.2) h.2
      refine ⟨hh.1, ?_⟩
      intro t ht
      cases t with
      | zero =>
        simp only [iterate_zero_apply, mass, hs.2.1, hs.2.2.1, cell]
        omega
      | succ t =>
        rw [iterate_succ_apply]
        exact hh.2 _ (by omega)
  have start : matchAt (initial p q) 0 0 29 48 0 := by
    refine ⟨?_,?_,?_,by decide⟩
    · intro i j _ _
      simp [initial]
    · change (⟨p,(0,1)⟩ : Ant) = ⟨cell p (0+29) 48, face 0⟩
      have hh : cell p (0+29) 48 = p := by ext <;> simp [cell]; omega
      rw [hh]; rfl
    · change (⟨q,(0,1)⟩ : Ant) = ⟨cell q (0+29) 48, face 0⟩
      have hh : cell q (0+29) 48 = q := by ext <;> simp [cell]; omega
      rw [hh]; rfl

  have initial_certificate : run 0 10296 (ready 49) 0 29 48 0 = true := by decide +kernel
  have block (w : ℕ) (hw : 49 ≤ w) :
      run w 104 (ready 2) tape 2 72 0 = true := by
    have hrun (n : ℕ) : run w n (ready 2) = run 49 n (ready 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext B i j d
        have hgood : good (w+i) j ↔ good (49+i) j := by simp only [good]; omega
        have hdec : decide (good (w+i) j) = decide (good (49+i) j) := by simp [hgood]
        have hcap : cap w = cap 49 := by simp [cap, show w ≠ 0 by omega]
        change (decide (i ≤ cap w) && decide (good (w+i) j) && _ && run w n (ready 2) _ _ _ _) =
          (decide (i ≤ cap 49) && decide (good (49+i) j) && _ && run 49 n (ready 2) _ _ _ _)
        rw [ih, hdec, hcap]
    rw [hrun]
    decide +kernel

  have travels (n : ℕ) (hn : n ≤ N+1) :
      matchAt (step^[10296+104*n] (initial p q)) (49+2*n) tape 2 72 0 ∧
      ∀ t < 10296+104*n, p.1+q.1+58-2*((52+2*n : ℕ) : ℤ) ≤
        mass (step^[t] (initial p q)) := by
    induction n with
    | zero =>
      simpa only [cap, if_true, zero_add, mul_zero, add_zero] using
        check 10296 0 49 0 29 48 0 _ start (by simp [cap]; omega) initial_certificate
    | succ n ih =>
      have hw : cap (49+2*n) = 5 := by simp [cap]
      have h := ih (by omega)
      have hh := check 104 (49+2*n) 2 _ _ _ _ _ h.1 (by omega) (block _ (by omega))
      constructor
      · rw [show 10296+104*(n+1)=104+(10296+104*n) by omega, iterate_add_apply,
          show 49+2*(n+1)=49+2*n+2 by omega]
        exact hh.1
      · intro t hlt
        by_cases he : t < 10296+104*n
        · have := h.2 t he
          omega
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
          rw [hr, add_comm (10296+104*n) r, iterate_add_apply]
          have := hh.2 r (by omega)
          omega
  let L := 10296+104*(N+1)
  have he : mass (step^[L] (initial p q)) = mass (step^[L%T] (initial p q)) :=
    position_sum _ _ _ hr L
  have hbound := (travels N (by omega)).2 (L%T) (lt_of_lt_of_le (Nat.mod_lt _ ht) hu)
  rw [← he] at hbound
  have last := (travels (N+1) (by omega)).1
  unfold L mass at hbound
  rw [last.2.1, last.2.2.1] at hbound
  simp only [cell] at hbound
  omega

lemma swap_return (p q : Cell) (t : ℕ) (h : Returns p q t) : Returns q p t := by
  let sw := fun s : Configuration => (⟨s.black,s.second,s.first⟩ : Configuration)
  have hc : Function.Commute step sw := by
    intro s
    have hh : toggle (toggle s.black s.second.position) s.first.position =
        toggle (toggle s.black s.first.position) s.second.position := by
      ext z
      simp only [toggle_mem]
      split_ifs <;> simp
    simp [step,sw,hh]
  unfold Returns at *
  dsimp only at *
  rw [show initial q p = sw (initial p q) by rfl, hc.iterate_left t (initial p q)]
  simp only [sw]
  exact ⟨h.1,h.2.imp And.symm And.symm⟩

lemma translate_return (p q z : Cell) (t : ℕ) (h : Returns p q t) :
    Returns (p+z) (q+z) t := by
  let sh := fun a : Ant => (⟨a.position+z,a.direction⟩ : Ant)
  let tr := fun s : Configuration =>
    (⟨s.black.image (·+z),sh s.first,sh s.second⟩ : Configuration)
  have ht (B : Finset Cell) (u : Cell) :
      toggle (B.image (·+z)) (u+z) = (toggle B u).image (·+z) := by
    have hinj : Injective (fun c : Cell => c+z) := fun _ _ he => add_right_cancel he
    have hm : u+z ∈ B.image (·+z) ↔ u ∈ B := by simp
    unfold toggle
    split_ifs with h₁ h₂ h₂
    · exact (Finset.image_erase hinj _ _).symm
    · exact False.elim (h₂ (hm.mp h₁))
    · exact False.elim (h₁ (hm.mpr h₂))
    · exact (Finset.image_insert _ _ _).symm
  have hm (B : Finset Cell) (a : Ant) :
      moveAnt (B.image (·+z)) (sh a) = sh (moveAnt B a) := by
    simp [sh, moveAnt]
    ext <;> simp <;> abel
  have hc : Function.Commute step tr := by
    intro s
    change (⟨toggle (toggle (s.black.image (·+z)) (s.first.position+z))
      (s.second.position+z), moveAnt _ (sh s.first), moveAnt _ (sh s.second)⟩ : Configuration) = _
    rw [ht,ht,hm,hm]
    rfl
  unfold Returns at *
  dsimp only at *
  have hi : initial (p+z) (q+z) = tr (initial p q) := by simp [tr,sh,initial]
  rw [hi, hc.iterate_left t (initial p q)]
  simp only [tr]
  exact ⟨congrArg (fun B : Finset Cell => B.image (·+z)) h.1,
    h.2.imp (And.imp (congrArg sh) (congrArg sh)) (And.imp (congrArg sh) (congrArg sh))⟩

lemma reorder (p q : Cell) (t : ℕ) (h : IsLeast {j | 0 < j ∧ Returns p q j} t) :
    IsLeast {j | 0 < j ∧ Returns q p j} t :=
  ⟨⟨h.1.1, swap_return p q t h.1.2⟩, fun j e => h.2 ⟨e.1, swap_return q p j e.2⟩⟩

lemma normalize (p q : Cell) (t : ℕ) (h : IsLeast {j | 0 < j ∧ Returns p q j} t) :
    IsLeast {j | 0 < j ∧ Returns 0 (q-p) j} t := by
  refine ⟨⟨h.1.1, ?_⟩,?_⟩
  · simpa [sub_eq_add_neg] using translate_return p q (-p) t h.1.2
  · rintro j ⟨hj,hr⟩
    exact h.2 ⟨hj, by simpa using translate_return 0 (q-p) p j hr⟩

/-- The finite window of offsets where the initial transient regions can meet. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

/-- The 46 possible odd diagonal differences outside the window. For large
    offsets the first return must also satisfy a linear lower bound. -/
def H2 : Prop :=
  ∀ x y : ℤ, 0 < x → (49 ≤ x ∨ y < -44 ∨ 44 < y) →
    -15 ≤ x-y → x-y ≤ 75 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T →
      (55 ≤ x → 52*x + 7436 < (T : ℤ)) → ∃ k : ℕ, T=4*(2*k+1)

lemma oriented (h₁ : H1) (h₂ : H2) (x y : ℤ) (hx : 0 < x)
    (ho : Odd x.natAbs) (he : Even y.natAbs) (T : ℕ)
    (h : IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T) : ∃ k : ℕ, T=4*(2*k+1) := by
  have hx' := ho
  have hy' := he
  obtain ⟨ox,hox⟩ := hx'
  obtain ⟨ey,hey⟩ := hy'
  have region : (x ≤ 47 ∧ -44 ≤ y ∧ y ≤ 44 ∧ -81 ≤ x-y ∧ x-y ≤ 81) ∨
      (-15 ≤ x-y ∧ x-y ≤ 75) := by
    by_contra hn
    refine escape 0 (x,y) T ?_ T h.1.1 h.1.2 (by omega)
    intro i j u v _ _ hj hi hv hu h₀ h₃
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h₀ h₃
    omega
  by_cases hw : x ≤ 47 ∧ -44 ≤ y ∧ y ≤ 44
  · exact h₁ x y hx hw.1 hw.2.1 hw.2.2 (by omega) (by omega) ho he T h
  · refine h₂ x y hx (by omega) (by omega) (by omega) ho he T h ?_
    intro hlarge
    by_contra! hsmall
    let n := (x-55).toNat/2
    have hh : x = 55+2*(n:ℤ) := by unfold n; omega
    refine escape 0 (x,y) n ?_ T h.1.1 h.1.2 (by omega)
    intro i j u v _ hu _ _ _ _ h₀
    simp only [Prod.fst_zero, sub_zero] at h₀
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_404618.main := by
  intro h₁ h₂ p q ho he T h
  rcases lt_or_ge p.1 q.1 with hlt | hge
  · exact oriented h₁ h₂ (q.1-p.1) (q.2-p.2) (by omega)
      (by rwa [← neg_sub p.1 q.1, Int.natAbs_neg]) (by rwa [← neg_sub p.2 q.2, Int.natAbs_neg]) T (normalize p q T h)
  · have hp : q.1 < p.1 := by obtain ⟨k,hk⟩ := ho; omega
    exact oriented h₁ h₂ (p.1-q.1) (p.2-q.2) (by omega) ho he T
      (normalize q p T (reorder p q T h))

end OMA.R_mo_404618_R2

