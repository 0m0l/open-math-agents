import OMAStatements.S_mo_284880
open OMA.S_mo_284880.RelTime
namespace Construction
abbrev Data := ℕ → ℕ → Bool

lemma runs {A B : Lang} {t : ℕ} (h : ∀ q, price q ≤ t → A q = B q)
    (p x w i : ℕ) : run A p x w t i = run B p x w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [run, ih, readBit]
    split
    · rw [h _ ‹_›]
    · rfl

lemma nd_eq {A B : Lang} {t : ℕ} (h : ∀ q, price q ≤ t → A q = B q)
    (p x : ℕ) : nondet A p x t = nondet B p x t := by
  unfold nondet
  split
  · unfold det; apply decide_eq_decide.mpr; simp only [out, runs h]
  · apply decide_eq_decide.mpr; simp only [out, runs h]

def row (q : ℕ) := q.unpair.2.unpair.1
def col (q : ℕ) := q.unpair.2.unpair.2

-- A positive tag stores the answer to a strictly shorter computation.
noncomputable def oracle (D : Data) (q : ℕ) : Bool :=
  if q.unpair.1 = 0 then D (row q) (col q)
  else if pad (row q) (col q) < price q then
    nondet (fun z => if _h : price z < price q then oracle D z else false)
      (row q).unpair.1 (col q) (budget (row q) (col q))
  else false
termination_by price q

lemma rule (D : Data) (q : ℕ) : oracle D q =
    if q.unpair.1 = 0 then D (row q) (col q)
    else if pad (row q) (col q) < price q then
      nondet (oracle D) (row q).unpair.1 (col q) (budget (row q) (col q))
    else false := by
  rw [oracle]
  split
  · rfl
  split
  · rename_i h
    apply nd_eq
    intro z hz
    exact dif_pos (lt_of_le_of_lt (hz.trans (le_max_left _ _)) h)
  · rfl

def Agree (D E : Data) (n : ℕ) := ∀ x : ℕ, x.size ≤ n → D x = E x

lemma stable {D E : Data} {n : ℕ} (h : Agree D E n) (q : ℕ)
    (hq : price q ≤ n) : oracle D q = oracle E q := by
  rw [rule D, rule E]
  split
  · rw [h (row q) ((le_max_left _ _).trans ((le_max_right _ _).trans hq))]
  split
  · rename_i hp
    apply nd_eq
    intro z hz
    have hl : price z < price q := lt_of_le_of_lt (hz.trans (le_max_left _ _)) hp
    exact stable h z (hl.le.trans hq)
  · rfl
termination_by price q

lemma size_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

lemma collapse (D : Data) : cls expo det (oracle D) = cls expo nondet (oracle D) := by
  ext L
  constructor
  · rintro ⟨p,k,h⟩
    exact ⟨2*p,k,fun x => by simpa [nondet, Nat.mul_div_cancel_left] using h x⟩
  rintro ⟨p,k,h⟩
  let e := Nat.pair p k
  refine ⟨2*e+1,k+e+1,fun x => ?_⟩
  have he : e.unpair = (p,k) := Nat.unpair_pair _ _
  have ht : pad e x < expo (k+e+1) x.size := by
    have h1 : poly k x.size ≤ poly (k+e+1) x.size :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) h1
    have h3 : x < 2^x.size := Nat.lt_size_self _
    unfold pad budget
    rw [he]
    simp only [expo, max_lt_iff]
    have h4 : 0 ≤ 2 ^ poly (k+e+1) x.size := Nat.zero_le _
    omega
  have hc : price (pack (2^pad e x) e x) = pad e x + 1 := by
    simp only [price, pack, Nat.unpair_pair, Nat.size_pow]
    have := size_self e
    have := size_self x
    unfold pad
    omega
  have ho : oracle D (pack (2^pad e x) e x) = L x := by
    rw [rule, hc, h]
    simp [row, col, pack, budget, he]
  have hj : (2*e+1)/2 = e := by omega
  have hm : (2*e+1)%2 = 1 := by omega
  generalize ha : expo (k+e+1) x.size = t at *
  cases t with
  | zero => omega
  | succ t =>
    simp only [det, out, run, advance, hm, or_true, if_true, query,
      show 2*e+1 ≠ 0 by omega, if_false, hj, readBit, hc, if_pos (show pad e x + 1 ≤ t + 1 by omega), ho]
    cases L x <;> rfl

noncomputable def test (D : Data) (x : ℕ) := nondet (oracle D) 1 x (poly 0 x.size)

lemma test_iff (D : Data) (x : ℕ) :
    test D x = true ↔ ∃ y : ℕ, y < 2^x.size ∧ D x y = true := by
  have hh (w : ℕ) : out (oracle D) 0 x w (poly 0 x.size) ≠ 0 ↔
      D x (w % 2^x.size) = true := by
    have hw := Nat.size_le.mpr (Nat.mod_lt w (show 0 < 2^x.size by positivity))
    have hp : price (pack 0 x (w % 2^x.size)) ≤ x.size + 2 := by
      simp [price, pack, hw, Nat.size_zero]
    have ho : oracle D (pack 0 x (w % 2^x.size)) = D x (w % 2^x.size) := by
      rw [rule]
      simp [pack, row, col]
    simp only [out, poly, zero_add, pow_one, run, advance, true_or, if_true,
      query, readBit, if_pos hp, ho]
    cases D x (w % 2^x.size) <;> decide
  simp only [test, nondet, show 1%2 ≠ 0 by decide, if_false, decide_eq_true_eq,
    show 1/2 = 0 by rfl, hh]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨_, Nat.mod_lt w (by positivity), h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y, by simp [poly]; have := Nat.size_le.mpr hy; omega,
      by rwa [Nat.mod_eq_of_lt hy]⟩

abbrev Block (X Y : ℕ) := Fin X → Bool × Fin Y
variable {X Y : ℕ}

noncomputable def patch (D : Data) (u : Fin X → ℕ) (f : Block X Y) : Data :=
  fun x y => if h : ∃ i, u i = x then
    (f h.choose).1 && decide ((f h.choose).2.val = y)
  else D x y

lemma at_row (D : Data) {u : Fin X → ℕ} (hu : Function.Injective u)
    (f : Block X Y) (i : Fin X) (y : ℕ) :
    patch D u f (u i) y = ((f i).1 && decide ((f i).2.val = y)) := by
  have h : ∃ j, u j = u i := ⟨_, rfl⟩
  simp only [patch, dif_pos h, hu h.choose_spec]

lemma at_test (D : Data) {u : Fin X → ℕ} (hu : Function.Injective u)
    (f : Block X Y) (i : Fin X) (hy : Y ≤ 2^(u i).size) :
    test (patch D u f) (u i) = (f i).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff]
  simp only [at_row D hu, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_,_,h,_⟩ => h, fun h => ⟨_, lt_of_lt_of_le (f i).2.isLt hy, h, rfl⟩⟩

-- Record the first positive query to each row, or its hidden column
-- when the row was never hit. Time is synchronized across the X runs.
abbrev Trace (X : ℕ) := ℕ → Fin X → ℕ

def Hit (u : Fin X → ℕ) (f : Block X Y) (a : Trace X) (r : Fin X) (i : ℕ) :=
  (f r).1 = true ∧ ∃ j, row (a i j) = u r ∧ col (a i j) = (f r).2.val

open Classical in
noncomputable def recRow (t : ℕ) (u : Fin X → ℕ) (f : Block X Y)
    (a : Trace X) (r : Fin X) : Fin Y ⊕ (Fin t × Fin X) :=
  if h : ∃ i, i < t ∧ Hit u f a r i then
    .inr (⟨Nat.find h,(Nat.find_spec h).1⟩, (Nat.find_spec h).2.2.choose)
  else .inl (f r).2

lemma recover {t i : ℕ} {u : Fin X → ℕ} {f g : Block X Y} {a b : Trace X}
    {r : Fin X} (eq : recRow t u f a r = recRow t u g b r)
    (hi : i < t) (same : ∀ m, m ≤ i → a m = b m) (hit : Hit u f a r i) :
    (g r).1 = true ∧ (f r).2 = (g r).2 := by
  classical
  have h : ∃ m, m < t ∧ Hit u f a r m := ⟨i,hi,hit⟩
  unfold recRow at eq
  rw [dif_pos h] at eq
  split at eq
  · rename_i k
    have ee := Prod.mk.inj (Sum.inr.inj eq)
    have et := congrArg Fin.val ee.1
    have ef := (Nat.find_spec h).2.2.choose_spec.2
    have eg := (Nat.find_spec k).2.2.choose_spec.2
    refine ⟨(Nat.find_spec k).2.1, Fin.ext ?_⟩
    have hh := same _ (Nat.find_min' h ⟨hi,hit⟩)
    change Nat.find h = Nat.find k at et
    exact ef.symm.trans ((congrArg col (congr (hh.trans (congrArg b et)) ee.2)).trans eg)
  · contradiction

lemma column {t : ℕ} {u : Fin X → ℕ} {f g : Block X Y} {a b : Trace X}
    {r : Fin X} (eq : recRow t u f a r = recRow t u g b r)
    (same : ∀ m, m ≤ t → a m = b m) : (f r).2 = (g r).2 := by
  classical
  by_cases h : ∃ m, m < t ∧ Hit u f a r m
  · obtain ⟨i,hi,hit⟩ := h
    exact (recover eq hi (fun m hm => same m (hm.trans hi.le)) hit).2
  unfold recRow at eq
  rw [dif_neg h] at eq
  split at eq
  · contradiction
  · exact Sum.inl.inj eq

lemma forward {t i : ℕ} {u : Fin X → ℕ} (hu : Function.Injective u)
    {f g : Block X Y} {a b : Trace X} (D : Data)
    (eq : recRow t u f a = recRow t u g b)
    (hi : i < t) (same : ∀ m, m ≤ i → a m = b m)
    (j : Fin X) (q : ℕ) (hq : a i j = q)
    (hp : patch D u f (row q) (col q) = true) :
    patch D u g (row q) (col q) = true := by
  by_cases h : ∃ r, u r = row q
  · obtain ⟨r,hr⟩ := h
    rw [← hr, at_row D hu, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    have hh := recover (congrFun eq r) hi same
      ⟨hp.1,j,by rw [hq,hr],by rw [hq,hp.2]⟩
    exact ⟨hh.1, by rw [← hh.2,hp.2]⟩
  simpa only [patch, dif_neg h] using hp

noncomputable def advice (t : ℕ) (D : Data) (z : Fin t × Fin t) :=
  nondet (oracle D) z.1.val.unpair.1 z.2.val (budget z.1.val z.2.val)

noncomputable def trace (p t : ℕ) (u : Fin X → ℕ) (D : Data) : Trace X :=
  fun i j => query p (u j) 0 (run (oracle D) p (u j) 0 t i)

noncomputable def record (p t : ℕ) (u : Fin X → ℕ) (D : Data) (f : Block X Y) :=
  (advice t (patch D u f), recRow t u f (trace p t u (patch D u f)))

lemma inject {p t : ℕ} {u : Fin X → ℕ} (hu : Function.Injective u) (D : Data)
    (ok : ∀ (f : Block X Y) (j : Fin X),
      det (oracle (patch D u f)) p (u j) t = (f j).1) :
    Function.Injective (record (Y := Y) p t u D) := by
  intro f g he
  let A := patch D u f
  let B := patch D u g
  let a := trace p t u A
  let b := trace p t u B
  have ha : advice t A = advice t B := congrArg Prod.fst he
  have hr : recRow t u f a = recRow t u g b := congrArg Prod.snd he
  have sim (n : ℕ) (hn : n ≤ t) (j : Fin X) :
      run (oracle A) p (u j) 0 t n = run (oracle B) p (u j) 0 t n := by
    induction n using Nat.strong_induction_on generalizing j with
    | h n ih =>
      cases n with
      | zero => rfl
      | succ i =>
        have same (m : ℕ) (hm : m ≤ i) : a m = b m :=
          funext fun z => congrArg (query p (u z) 0) (ih m (by omega) (by omega) z)
        have ans : readBit (oracle A) t (b i j) = readBit (oracle B) t (b i j) := by
          let q := b i j
          change readBit _ _ q = readBit _ _ q
          unfold readBit
          split
          · rename_i hq
            rw [rule A,rule B]
            split
            · apply Bool.eq_iff_iff.mpr
              exact ⟨forward hu D hr hn same j q (congrFun (same i le_rfl) j),
                forward hu D hr.symm hn (fun m h => (same m h).symm) j q rfl⟩
            split
            · rename_i hpad
              have small := lt_of_lt_of_le hpad hq
              simp only [pad, max_lt_iff] at small
              exact congrFun ha (⟨row q,small.2.1⟩,⟨col q,small.2.2⟩)
            · rfl
          · rfl
        simp only [run, ih i (by omega) (by omega) j]
        exact congrArg (advance p _) ans
  funext j
  apply Prod.ext
  · rw [← ok f j, ← ok g j]
    exact congrArg (fun s : State => decide (s.2 1 ≠ 0)) (sim t le_rfl j)
  · exact column (congrFun hr j) fun m hm =>
      funext fun z => congrArg (query p (u z) 0) (sim m hm z)

lemma shortage {t X Y : ℕ} (ht : 0 < t) (hx : X = 2*(t*t)) (hy : 3*(t*X) < Y) :
    2^(t*t) * (Y+t*X)^X < (2*Y)^X := by
  have h : 2 * (Y+t*X)^2 < (2*Y)^2 := by
    have h1 : (3*(Y+t*X))^2 < (4*Y)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    nlinarith
  have hh := Nat.pow_lt_pow_left h (show t*t ≠ 0 by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← hx] at hh
  exact hh

open Filter in
lemma room (k N : ℕ) :
    ∃ n ≥ N, 6 * (poly k (n+1))^3 < 2^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt ((k+1)*3) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨m,hm,hN⟩ := ((h.eventually (gt_mem_nhds (show (0:ℝ) < 1/48 by norm_num))).and
    (eventually_ge_atTop (N+3))).exists
  have hh : 48 * m^((k+1)*3) < 2^m := by
    have h' := (div_lt_iff₀ (show (0:ℝ) < 2^m by positivity)).mp hm
    have hh' : 48 * (m:ℝ)^((k+1)*3) < 2^m := by linarith
    exact_mod_cast hh'
  refine ⟨m-3, by omega, ?_⟩
  generalize hn : m-3 = n
  have he : m = n+3 := by omega
  rw [he, pow_add, pow_mul] at hh
  unfold poly
  rw [show n+1+2 = n+3 by omega]
  norm_num at hh
  omega

lemma extend (D : Data) (N p k : ℕ) :
    ∃ E : Data, Agree D E N ∧ ∃ x : ℕ, test E x ≠ det (oracle E) p x (poly k x.size) := by
  obtain ⟨n,hn,hroom⟩ := room k N
  let t := poly k (n+1)
  let X := 2*(t*t)
  let Y := 2^n
  have ht : 0 < t := by unfold t poly; positivity
  have hy : 3*(t*X) < Y := by
    change 6*t^3 < Y at hroom
    unfold X
    nlinarith
  have hx : X ≤ Y := by nlinarith [Nat.mul_le_mul_right X ht]
  let u := fun i : Fin X => 2^n + i.val
  have hu : Function.Injective u := fun i j h => Fin.ext (Nat.add_left_cancel h)
  have hs (i : Fin X) : (u i).size = n+1 := by
    have h1 : n < (u i).size := Nat.lt_size.mpr (Nat.le_add_right _ _)
    have h2 : (u i).size ≤ n+1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have hi : i.val < 2^n := i.isLt.trans_le hx
      unfold u
      omega
    omega
  by_contra! h
  have ok (f : Block X Y) (i : Fin X) :
      det (oracle (patch D u f)) p (u i) t = (f i).1 := by
    have hag : Agree D (patch D u f) N := by
      intro x hsmall
      have no : ¬ ∃ j, u j = x := by
        rintro ⟨j,rfl⟩
        rw [hs] at hsmall
        omega
      funext y
      simp only [patch, dif_neg no]
    have yes := h _ hag (u i)
    rw [hs] at yes
    exact yes.symm.trans (at_test D hu f i (by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := Fintype.card_le_of_injective _ (inject hu D ok)
  simp only [Block, Fintype.card_fun, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin] at hc
  exact (not_le_of_gt (shortage ht rfl hy)) hc

-- Freeze every data row visible to the two computations at this stage.
abbrev Stage := ℕ × Data
def progress (i : ℕ) (s r : Stage) :=
  s.1 < r.1 ∧ Agree s.2 r.2 s.1 ∧
  ∀ F, Agree r.2 F r.1 → ∃ x, test F x ≠
    det (oracle F) i.unpair.1 x (poly i.unpair.2 x.size)

lemma canProgress (i : ℕ) (s : Stage) : ∃ r, progress i s r := by
  obtain ⟨E,ha,x,hx⟩ := extend s.2 s.1 i.unpair.1 i.unpair.2
  let t := poly i.unpair.2 x.size
  let m := max (s.1+1) (max (poly 0 x.size) t)
  refine ⟨(m,E), show s.1 < m by unfold m; omega, ha, ?_⟩
  intro F hf
  change Agree E F m at hf
  have same {b : ℕ} (hb : b ≤ m) (q : ℕ) (hq : price q ≤ b) :=
    stable hf q (hq.trans hb)
  have h1 : test E x = test F x :=
    nd_eq (same (show poly 0 x.size ≤ m by unfold m; omega)) _ _
  have h2 : det (oracle E) i.unpair.1 x t = det (oracle F) i.unpair.1 x t :=
    congrArg (fun s : State => decide (s.2 1 ≠ 0))
      (runs (same (show t ≤ m by unfold m; omega)) _ _ _ _)
  refine ⟨x, ?_⟩
  exact fun h => hx (h1.trans (h.trans h2.symm))

noncomputable def stages : ℕ → Stage
  | 0 => (0, fun _ _ => false)
  | i+1 => (canProgress i (stages i)).choose

lemma nextStage (i : ℕ) : progress i (stages i) (stages (i+1)) :=
  (canProgress i (stages i)).choose_spec

lemma persists (i j : ℕ) (h : i ≤ j) :
    (stages i).1 ≤ (stages j).1 ∧ Agree (stages i).2 (stages j).2 (stages i).1 := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ j _ ih =>
    have h := nextStage j
    exact ⟨ih.1.trans h.1.le,fun x hx =>
      (ih.2 x hx).trans (h.2.1 x (hx.trans ih.1))⟩

noncomputable def finalData : Data := fun x => (stages x.size).2 x

lemma fixedRows (i : ℕ) : Agree (stages i).2 finalData (stages i).1 := by
  intro x hx
  rcases le_total i x.size with h | h
  · exact (persists _ _ h).2 x hx
  · have hh (n : ℕ) : n ≤ (stages n).1 := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (nextStage n).1)
    exact ((persists _ _ h).2 x (hh x.size)).symm

lemma separation : cls poly det (oracle finalData) ≠ cls poly nondet (oracle finalData) := by
  intro he
  have hn : test finalData ∈ cls poly nondet (oracle finalData) := ⟨1,0,fun _ => rfl⟩
  rw [← he] at hn
  obtain ⟨p,k,h⟩ := hn
  have bad := (nextStage (Nat.pair p k)).2.2 finalData (fixedRows _)
  rw [Nat.unpair_pair] at bad
  obtain ⟨x,hx⟩ := bad
  exact hx (h x)

lemma identityReduction (B : Lang) : reduces B B := by
  refine ⟨2,0,fun x => ?_⟩
  have halt (t i : ℕ) : run (fun _ => false) 2 x 0 t i =
      run (fun _ => false) 2 x 0 t 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [run, ih]
      rfl
  unfold out
  rw [halt]
  rfl

end Construction
open Construction

theorem OMA.solution : type_of% @OMA.S_mo_284880.main := by
  let B := oracle finalData
  exact ⟨{L | reduces L B}, B, ⟨identityReduction B, fun _ h => h⟩,
    collapse finalData, separation⟩
