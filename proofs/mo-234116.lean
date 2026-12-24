import OMAStatements.S_mo_234116
import Mathlib

open Nat.Partrec OMA.S_mo_234116.Chaitin

namespace OMA_H_S

variable (T : Set Form) (E : ℕ → ℕ) (R : Graph)

lemma val_num (v : ℕ → ℕ) (i : ℕ) : val standard v (.num i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

lemma num_inj (A : Arith) (hQ : Q A) (v : ℕ → A.D) : ∀ a b : ℕ, val A v (.num a) = val A v (.num b) → a = b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (hQ.1 _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (hQ.1 _)
    | succ b => rw [ih b (hQ.2.1 h)]

lemma holds_excl (A : Arith) (v : ℕ → A.D) (U : Machine) (x n : ℕ) :
    holds A v (excludeUpTo R U x n) ↔ ∀ p, 0 < p → p ≤ n → ¬ holds A v (emits R U p x) := by
  induction n with
  | zero =>
    constructor
    · intro _ p h1 h2; omega
    · intro _; exact rfl
  | succ n ih =>
    change (holds A v (excludeUpTo R U x n) ∧ ¬ holds A v (emits R U (n+1) x)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ p hp hle
      rcases Nat.lt_or_ge p (n+1) with h | h
      · exact h1 p hp (by omega)
      · have : p = n+1 := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun p hp hle => h p hp (by omega), h (n+1) (by omega) le_rfl⟩

lemma holds_emits (hR : Represents R) (U : Machine) (p x : ℕ) (v : ℕ → ℕ) :
    holds standard v (emits R U p x) ↔ x ∈ run U p := by
  unfold emits run
  split_ifs
  · change val standard v (.num (tab p)) = val standard v (.num x) ↔ _
    rw [val_num, val_num, Part.mem_some_iff]
    exact eq_comm
  · exact hR.1 _ _ _ _

lemma bits_lt (p m : ℕ) (hp : 0 < p) : bits p < m ↔ p < 2^m := by
  unfold bits
  rw [← Nat.size_le]
  have : 0 < p.size := Nat.size_pos.2 hp
  omega

lemma std (hR : Represents R) (U : Machine) (x m : ℕ) :
    satisfies standard (lower R U x m) ↔ Kge U x m := by
  have key : ∀ v, holds standard v (lower R U x m) ↔ Kge U x m := by
    intro v
    unfold lower Kge
    rw [holds_excl]
    have h2 : 0 < 2^m := Nat.two_pow_pos m
    constructor
    · intro h p hp hb hx
      have := (bits_lt p m hp).1 hb
      exact h p hp (by omega) ((holds_emits R hR U p x v).2 hx)
    · intro h p hp hle hx
      exact h p hp ((bits_lt p m hp).2 (by omega)) ((holds_emits R hR U p x v).1 hx)
  exact ⟨fun h => (key (fun _ => (0:ℕ))).1 (h _), fun h v => (key v).2 h⟩

lemma sound (hT : ∃ A, Model T A) (hR : Represents R) (U : Machine) (x m : ℕ)
    (h : Proves T (lower R U x m)) : Kge U x m := by
  intro p hp hb hx
  obtain ⟨A, hA⟩ := hT
  have h1 := h A hA (fun _ => A.z)
  unfold lower at h1
  rw [holds_excl] at h1
  have h2 := (bits_lt p m hp).1 hb
  refine h1 p hp (by omega) ?_
  unfold emits
  unfold run at hx
  split_ifs at hx ⊢
  · rw [Part.mem_some_iff] at hx
    subst hx
    exact rfl
  · exact hR.2 _ _ _ hx A hA.1 _

lemma table (U : Machine) (x m : ℕ) (hm : m ≤ U.cut)
    (h : ∀ p, 0 < p → p < 2^m → tab p ≠ x) : Proves T (lower R U x m) := by
  intro A hA v
  unfold lower
  rw [holds_excl]
  intro p hp hle hh
  have h2 : 0 < 2^m := Nat.two_pow_pos m
  have h3 : 2^m ≤ 2^U.cut := Nat.pow_le_pow_right (by norm_num) hm
  unfold emits at hh
  rw [if_pos (by omega)] at hh
  exact h p hp (by omega) (num_inj A hA.1 v _ _ hh)

lemma clog_size (m : ℕ) (hm : 0 < m) : Nat.clog 2 m = Nat.size (m-1) := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
  omega

lemma word (m : ℕ) (hm : 0 < m) : 0 < searchWord m ∧ bits (searchWord m) = 1 + Nat.clog 2 m + 0 := by
  unfold searchWord
  split_ifs with h
  · subst h
    refine ⟨by norm_num, ?_⟩
    rw [Nat.clog_one_right]
    unfold bits
    have : Nat.size 2 = 2 := by
      have h1 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
      have h2 : 1 < Nat.size 2 := Nat.lt_size.2 (by norm_num)
      omega
    omega
  · refine ⟨by omega, ?_⟩
    have h4 : 4 * (m-1) = (m-1) <<< 2 := by
      rw [Nat.shiftLeft_eq]; omega
    unfold bits
    rw [h4, Nat.size_shiftLeft (by omega), clog_size m hm]
    omega

lemma impl (hT : ∃ A, Model T A) (hE : ∀ a, (∃ t, E t = a.g) ↔ Proves T a)
    (U : Machine) (hc : U.cut ≤ 3)
    (hrun : ∀ m, 0 < m → run U (searchWord m) = search E R U m) :
    SearchImplementation T E R U := by
  intro m hm
  have tb : m ≤ U.cut → Proves T (lower R U m m) := by
    intro h
    apply table T R U m m h
    intro p hp hlt
    unfold tab
    split_ifs with h1 h2
    · omega
    · have : m ≠ 1 := by
        intro e; subst e; omega
      omega
    · have h3 : m ≠ 1 := by intro e; subst e; omega
      have h4 : m ≠ 2 := by intro e; subst e; omega
      omega
  have sp : ∀ x, x ∈ search E R U m → Proves T (lower R U x m) := by
    intro x hx
    unfold search at hx
    split_ifs at hx with h
    · rw [Part.mem_some_iff] at hx
      subst hx
      exact tb h
    · obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hx
      unfold hit at ht
      split_ifs at ht with h1
      · simp at ht
        subst ht
        exact (hE _).1 ⟨_, h1⟩
      · simp at ht
  refine ⟨(word m hm).1, (word m hm).2, hrun m hm, ⟨?_, ?_⟩, sp⟩
  · intro h
    exact ⟨_, sp _ (Part.get_mem h)⟩
  · rintro ⟨x, hx⟩
    unfold search
    split_ifs with h
    · trivial
    · obtain ⟨t, ht⟩ := (hE _).2 hx
      rw [Nat.rfindOpt_dom]
      refine ⟨Nat.pair t x, x, ?_⟩
      unfold hit
      rw [Nat.unpair_pair]
      simp [ht]

def pw (a : ℕ) : ℕ := Nat.rec 1 (fun _ y => 2*y) a
lemma pw_eq (a : ℕ) : pw a = 2^a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change 2 * pw a = _
    rw [ih, pow_succ']
lemma pw_comp : Computable pw := by
  have : Primrec pw := by
    have h := Primrec.nat_rec₁ (α := ℕ) 1 (f := fun _ y => 2*y)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
    exact h
  exact this.to_comp

def val2 (q : ℕ) : Part ℕ := Nat.rfind (fun a => Part.some (!((q+1) % pw (a+1) == 0)))

def univ (q : ℕ) : Part ℕ :=
  (val2 q).bind (fun a => Code.eval (Denumerable.ofNat Code (a-2)) ((q+1) / pw a / 2))

lemma univ_part : Partrec univ := by
  have h1 : Partrec val2 := by
    apply Partrec.rfind
    have : Computable (fun z : ℕ × ℕ => !((z.1+1) % pw (z.2+1) == 0)) := by
      have a : Computable (fun z : ℕ × ℕ => (z.1+1) % pw (z.2+1)) :=
        Primrec.nat_mod.to_comp.comp (Computable.succ.comp Computable.fst)
          (pw_comp.comp (Computable.succ.comp Computable.snd))
      exact Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp a (Computable.const 0))
    exact this.partrec
  refine h1.bind ?_
  refine Code.eval_part.comp ?_ ?_
  · exact (Computable.ofNat Code).comp (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 2))
  · exact Primrec.nat_div.to_comp.comp (Primrec.nat_div.to_comp.comp
      (Computable.succ.comp Computable.fst) (pw_comp.comp Computable.snd)) (Computable.const 2)

lemma univ_spec (n p : ℕ) : univ (p * 2^(n+3) + 2^(n+2) - 1) = Code.eval (Denumerable.ofNat Code n) p := by
  set q := p * 2^(n+3) + 2^(n+2) - 1 with hq
  have h0 : 0 < 2^(n+2) := Nat.two_pow_pos _
  have h1 : q + 1 = 2^(n+2) * (2*p+1) := by
    have : p * 2^(n+3) = 2^(n+2) * (2*p) := by
      rw [show n+3 = (n+2)+1 from rfl, pow_succ]; ring
    rw [mul_add, mul_one, ← this]; omega
  have h2 : val2 q = Part.some (n+2) := by
    apply Part.eq_some_iff.2
    unfold val2
    refine Nat.mem_rfind.2 ⟨?_, ?_⟩
    · rw [Part.mem_some_iff, pw_eq, h1, pow_succ 2 (n+2), Nat.mul_mod_mul_left]
      have : (2*p+1) % 2 = 1 := by omega
      rw [this]
      simp
    · intro m hm
      rw [Part.mem_some_iff, pw_eq, h1]
      have : 2^(m+1) ∣ 2^(n+2) * (2*p+1) :=
        Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
      rw [Nat.mod_eq_zero_of_dvd this]
      rfl
  unfold univ
  rw [h2, Part.bind_some, pw_eq, h1, Nat.mul_div_cancel_left _ h0]
  congr 2
  omega

variable (hR : Represents R)

lemma search_part (hE : Computable E)
    (hRc : Computable (fun z : Code × ℕ × ℕ => (R z.1 z.2.1 z.2.2).g)) (cut : ℕ) :
    Partrec₂ (fun (c : Code) (m : ℕ) => search E R ⟨cut, c⟩ m) := by
  obtain ⟨st, hst⟩ : ∃ st : Code × ℕ → ℕ × ℕ → ℕ, st = fun z w => Nat.pair 2 (Nat.pair w.2 (Nat.pair 1
      (bif decide (w.1+1 < 2^cut) then Nat.pair 0 (Nat.pair (Nat.pair 1 (tab (w.1+1))) (Nat.pair 1 z.2))
        else (R z.1 (w.1+1) z.2).g))) := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℕ, g0 = (Form.eq (.num 0) (.num 0)).g := ⟨_, rfl⟩
  let G : Code × ℕ → ℕ → ℕ := fun z n => Nat.rec g0 (fun k y => st z (k, y)) n
  have Gspec : ∀ c x n, G (c, x) n = (excludeUpTo R ⟨cut, c⟩ x n).g := by
    intro c x n
    induction n with
    | zero => exact hg0
    | succ n ih =>
      change st (c, x) (n, G (c, x) n) =
        Nat.pair 2 (Nat.pair (excludeUpTo R ⟨cut, c⟩ x n).g (Nat.pair 1 (emits R ⟨cut, c⟩ (n+1) x).g))
      rw [ih, hst]
      dsimp only
      unfold emits
      by_cases h : n+1 < 2^cut
      · simp only [h, if_true, decide_true, cond_true]
        simp only [Form.g, Term.g]
      · simp only [h, if_false, decide_false, cond_false]
  have tabc : Computable tab := by
    have : Primrec tab := by
      unfold tab
      exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
        (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4)) (Primrec.const 1) (Primrec.const 2))
    exact this.to_comp
  have stc : Computable₂ st := by
    have hk : Computable (fun w : (Code × ℕ) × ℕ × ℕ => w.2.1 + 1) :=
      Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hx : Computable (fun w : (Code × ℕ) × ℕ × ℕ => w.1.2) := Computable.snd.comp Computable.fst
    have hcd : Computable (fun w : (Code × ℕ) × ℕ × ℕ => decide (w.2.1+1 < 2^cut)) := by
      have : Primrec (fun k : ℕ => decide (k < 2^cut)) :=
        (Primrec.nat_lt.comp Primrec.id (Primrec.const (2^cut))).decide
      exact this.to_comp.comp hk
    have pr := Primrec₂.natPair.to_comp
    have h1 : Computable (fun w : (Code × ℕ) × ℕ × ℕ =>
        Nat.pair 0 (Nat.pair (Nat.pair 1 (tab (w.2.1+1))) (Nat.pair 1 w.1.2))) :=
      pr.comp (Computable.const 0) (pr.comp (pr.comp (Computable.const 1) (tabc.comp hk))
        (pr.comp (Computable.const 1) hx))
    have h2 : Computable (fun w : (Code × ℕ) × ℕ × ℕ => (R w.1.1 (w.2.1+1) w.1.2).g) :=
      hRc.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair hk hx))
    have all := pr.comp (Computable.const 2) (pr.comp (Computable.snd.comp (Computable.snd (α := Code × ℕ) (β := ℕ × ℕ)))
        (pr.comp (Computable.const 1) (Computable.cond hcd h1 h2)))
    rw [hst]
    exact all
  have Gc : Computable₂ G := by
    have s2 : Computable₂ (fun (w : (Code × ℕ) × ℕ) (q : ℕ × ℕ) => st w.1 q) :=
      stc.comp (Computable.fst.comp Computable.fst) Computable.snd
    have := Computable.nat_rec (f := fun w : (Code × ℕ) × ℕ => w.2) (g := fun _ => g0)
      (h := fun w q => st w.1 q) Computable.snd (Computable.const g0) s2
    exact this
  have hitc : Computable₂ (fun (z : Code × ℕ) (t : ℕ) => hit E R ⟨cut, z.1⟩ z.2 t) := by
    have ht2 : Computable (fun w : (Code × ℕ) × ℕ => w.2.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have ht1 : Computable (fun w : (Code × ℕ) × ℕ => w.2.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hn : Computable (fun w : (Code × ℕ) × ℕ => 2^w.1.2 - 1) :=
      Primrec.nat_sub.to_comp.comp (pw_comp.comp (Computable.snd.comp Computable.fst))
        (Computable.const 1) |>.of_eq (fun w => by rw [pw_eq])
    have hG : Computable (fun w : (Code × ℕ) × ℕ => G (w.1.1, w.2.unpair.2) (2^w.1.2 - 1)) :=
      Gc.comp (Computable.pair (Computable.fst.comp Computable.fst) ht2) hn
    have hb := Primrec.beq.to_comp.comp (hE.comp ht1) hG
    refine (Computable.cond hb (Computable.option_some.comp ht2) (Computable.const none)).of_eq ?_
    intro w
    unfold hit lower
    rw [Gspec]
    by_cases h : E w.2.unpair.1 = (excludeUpTo R ⟨cut, w.1.1⟩ w.2.unpair.2 (2^w.1.2 - 1)).g
    · simp [h]
    · rw [beq_eq_false_iff_ne.2 h]; exact (if_neg h).symm
  have hd : Computable (fun z : Code × ℕ => decide (z.2 ≤ cut)) := by
    have : Primrec (fun k : ℕ => decide (k ≤ cut)) :=
      (Primrec.nat_le.comp Primrec.id (Primrec.const cut)).decide
    exact this.to_comp.comp Computable.snd
  refine (Partrec.cond hd Computable.snd.partrec (Partrec.rfindOpt hitc)).of_eq ?_
  intro z
  unfold search
  by_cases h : z.2 ≤ cut
  · simp [h]
  · simp [h]

lemma run_part (U : Machine) : Partrec (run U) := by
  have hd : Computable (fun p : ℕ => decide (p < 2^U.cut)) := by
    have : Primrec (fun k : ℕ => decide (k < 2^U.cut)) :=
      (Primrec.nat_lt.comp Primrec.id (Primrec.const (2^U.cut))).decide
    exact this.to_comp
  have tabc : Computable tab := by
    have : Primrec tab := by
      unfold tab
      exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
        (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4)) (Primrec.const 1) (Primrec.const 2))
    exact this.to_comp
  have he : Partrec U.tailCode.eval := Code.eval_part.comp (Computable.const U.tailCode) Computable.id
  refine (Partrec.cond hd tabc.partrec he).of_eq ?_
  intro p
  unfold run
  by_cases h : p < 2^U.cut
  · simp [h]
  · simp [h]

lemma optimal (U : Machine) (hc : U.cut ≤ 3)
    (h : ∀ n p, 0 < p → U.tailCode.eval (p * 2^(n+3) + 2^(n+2) - 1) = univ (p * 2^(n+3) + 2^(n+2) - 1)) :
    Optimal U := by
  refine ⟨run_part U, fun i => ?_⟩
  let n := Encodable.encode i
  refine ⟨n+3, fun p hp => ?_⟩
  have h4 : 4 ≤ 2^(n+2) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ n+2 by omega)
    simpa using this
  have h8 : 2^(n+3) = 2 * 2^(n+2) := by rw [pow_succ']
  have hge : 2^(n+3) ≤ p * 2^(n+3) := Nat.le_mul_of_pos_left _ hp
  set q := p * 2^(n+3) + 2^(n+2) - 1 with hq
  have hq0 : 0 < q := by omega
  refine ⟨q, hq0, ?_, ?_⟩
  · have hs : p < 2^p.size := Nat.lt_size_self p
    have hps : 0 < p.size := Nat.size_pos.2 hp
    have : q.size ≤ p.size + (n+3) := by
      rw [Nat.size_le, pow_add]
      have : (p+1) * 2^(n+3) ≤ 2^p.size * 2^(n+3) := Nat.mul_le_mul_right _ hs
      rw [add_mul, one_mul] at this
      omega
    unfold bits
    omega
  · have h3 : 2^U.cut ≤ 2^3 := Nat.pow_le_pow_right (by norm_num) hc
    have hnot : ¬ q < 2^U.cut := by
      have : (2:ℕ)^3 = 8 := by norm_num
      omega
    unfold run
    rw [if_neg hnot, h n p hp, univ_spec]
    simp [n]

lemma noproof (hT : ∃ A, Model T A) (hR : Represents R) (U : Machine)
    (hS : SearchImplementation T E R U) (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (hlt : q < 2^k)
    (hr : run U q = search E R U k) : ¬ ∃ x, Proves T (lower R U x k) := by
  intro h
  obtain ⟨_, _, _, hd, hs⟩ := hS k hk
  have hdom := hd.2 h
  have hmem := Part.get_mem hdom
  have := sound T R hT hR U _ _ (hs _ hmem)
  refine this q hq ((bits_lt q k hq).2 hlt) ?_
  rw [hr]
  exact hmem

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_234116.main := by
  intro T E R hT hEc hE hR hRc
  refine ⟨std R hR, 4, ?_⟩
  have SU := search_part E R hEc hRc 3
  have SV := search_part E R hEc hRc 2
  have PU : Partrec₂ (fun (c : Code) (q : ℕ) =>
      bif q % 2 == 1 then univ q else search E R ⟨3, c⟩ (q/4+1)) := by
    have hq : Computable (fun z : Code × ℕ => z.2) := Computable.snd
    have hodd : Computable (fun z : Code × ℕ => z.2 % 2 == 1) :=
      Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp hq (Computable.const 2)) (Computable.const 1)
    exact Partrec.cond hodd (univ_part.comp hq) (SU.comp Computable.fst
      (Computable.succ.comp (Primrec.nat_div.to_comp.comp hq (Computable.const 4))))
  have PV : Partrec₂ (fun (c : Code) (q : ℕ) =>
      bif q == 5 then search E R ⟨2, c⟩ 3 else bif q == 6 then Part.some 3 else
      bif q % 2 == 1 then univ q else search E R ⟨2, c⟩ (q/4+1)) := by
    have hq : Computable (fun z : Code × ℕ => z.2) := Computable.snd
    have hodd : Computable (fun z : Code × ℕ => z.2 % 2 == 1) :=
      Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp hq (Computable.const 2)) (Computable.const 1)
    have h5 : Computable (fun z : Code × ℕ => z.2 == 5) := Primrec.beq.to_comp.comp hq (Computable.const 5)
    have h6 : Computable (fun z : Code × ℕ => z.2 == 6) := Primrec.beq.to_comp.comp hq (Computable.const 6)
    exact Partrec.cond h5 (SV.comp Computable.fst (Computable.const 3))
      (Partrec.cond h6 (Computable.const 3).partrec
      (Partrec.cond hodd (univ_part.comp hq) (SV.comp Computable.fst
      (Computable.succ.comp (Primrec.nat_div.to_comp.comp hq (Computable.const 4))))))
  obtain ⟨cu, hcu⟩ := Code.fixed_point₂ PU
  obtain ⟨cv, hcv⟩ := Code.fixed_point₂ PV
  let U : Machine := ⟨3, cu⟩
  let V : Machine := ⟨2, cv⟩
  have hUt : ∀ q, U.tailCode.eval q = bif q % 2 == 1 then univ q else search E R U (q/4+1) :=
    fun q => congrFun hcu q
  have hVt : ∀ q, V.tailCode.eval q = bif q == 5 then search E R V 3 else bif q == 6 then Part.some 3 else
      bif q % 2 == 1 then univ q else search E R V (q/4+1) := fun q => congrFun hcv q
  have hUc : U.cut = 3 := rfl
  have hVc : V.cut = 2 := rfl
  have runbig : ∀ (W : Machine) q, ¬ q < 2^W.cut → run W q = W.tailCode.eval q := by
    intro W q h; unfold run; rw [if_neg h]
  have runsmall : ∀ (W : Machine) q, q < 2^W.cut → run W q = Part.some (tab q) := by
    intro W q h; unfold run; rw [if_pos h]
  have small : ∀ (W : Machine) m, m ≤ W.cut → search E R W m = Part.some m := by
    intro W m h; unfold search; rw [if_pos h]
  have IU : SearchImplementation T E R U := by
    apply impl T E R hT hE U (le_of_eq hUc)
    intro m hm
    unfold searchWord
    split_ifs with h
    · subst h
      rw [runsmall U 2 (by rw [hUc]; norm_num), small U 1 (by omega)]
      rfl
    · by_cases h2 : m = 2
      · subst h2
        rw [runsmall U _ (by rw [hUc]; norm_num), small U 2 (by omega)]
        rfl
      · rw [runbig U _ (by rw [hUc]; omega), hUt]
        have a : 4*(m-1) % 2 = 0 := by omega
        have b : 4*(m-1)/4+1 = m := by omega
        rw [a, b]; rfl
  have IV : SearchImplementation T E R V := by
    apply impl T E R hT hE V (by rw [hVc]; norm_num)
    intro m hm
    unfold searchWord
    split_ifs with h
    · subst h
      rw [runsmall V 2 (by rw [hVc]; norm_num), small V 1 (by omega)]
      rfl
    · rw [runbig V _ (by rw [hVc]; omega), hVt]
      have a : 4*(m-1) % 2 = 0 := by omega
      have b : 4*(m-1)/4+1 = m := by omega
      have c : 4*(m-1) ≠ 5 := by omega
      have d : 4*(m-1) ≠ 6 := by omega
      rw [beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 d, a, b]; rfl
  have OU : Optimal U := by
    apply optimal U (le_of_eq hUc)
    intro n p _
    have h4 : 2^(n+2) = 4 * 2^n := by rw [pow_add]; ring
    have h8 : 2^(n+3) = 8 * 2^n := by rw [pow_add]; ring
    have h1 := Nat.two_pow_pos n
    have hodd : (p * 2^(n+3) + 2^(n+2) - 1) % 2 = 1 := by
      rw [h4, h8, show p * (8 * 2^n) = 8 * (p * 2^n) by ring]; omega
    rw [hUt, hodd]; rfl
  have OV : Optimal V := by
    apply optimal V (by rw [hVc]; norm_num)
    intro n p hp
    have h4 : 2^(n+2) = 4 * 2^n := by rw [pow_add]; ring
    have h8 : 2^(n+3) = 8 * 2^n := by rw [pow_add]; ring
    have h1 := Nat.two_pow_pos n
    have h2 : 0 < p * 2^n := Nat.mul_pos hp h1
    have e : p * 2^(n+3) = 8 * (p * 2^n) := by rw [h8]; ring
    have hodd : (p * 2^(n+3) + 2^(n+2) - 1) % 2 = 1 := by omega
    have c : p * 2^(n+3) + 2^(n+2) - 1 ≠ 5 := by omega
    have d : p * 2^(n+3) + 2^(n+2) - 1 ≠ 6 := by omega
    rw [hVt, beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 d, hodd]; rfl
  have t3 : ∀ m ≤ 3, Proves T (lower R U 3 m) := by
    intro m hm
    apply table T R U 3 m (by rw [hUc]; exact hm)
    intro p _ _
    unfold tab
    split_ifs <;> omega
  have CU : IsC T R U 4 := by
    constructor
    · refine noproof T E R hT hR U IU 4 12 (by norm_num) (by norm_num) (by norm_num) ?_
      have := (IU 4 (by norm_num)).2.2.1
      simpa [searchWord] using this
    · intro m hm
      by_contra hc
      exact hm ⟨3, t3 m (by omega)⟩
  have V3 : ¬ ∃ x, Proves T (lower R V x 3) := by
    refine noproof T E R hT hR V IV 3 5 (by norm_num) (by norm_num) (by norm_num) ?_
    rw [runbig V 5 (by rw [hVc]; norm_num), hVt]
    simp
  let S : Set ℕ := {m | ¬ ∃ x, Proves T (lower R V x m)}
  have CV : IsC T R V (sInf S) :=
    ⟨Nat.sInf_mem (s := S) ⟨3, V3⟩, fun _ h => Nat.sInf_le h⟩
  have le3 : sInf S ≤ 3 := Nat.sInf_le V3
  refine ⟨sInf S, ?_, by omega, U, V, OU, OV, IU, IV, CU, CV, ?_, ?_⟩
  · constructor
    · have : Nat.clog 2 4 ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
      change 1 + Nat.clog 2 4 + 0 < 4
      omega
    · intro m hm
      change 1 + Nat.clog 2 m + 0 < m at hm
      by_contra hc
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl
      · have : Nat.clog 2 2 ≤ 0 := by omega
        rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
        omega
      · have : Nat.clog 2 3 ≤ 1 := by omega
        rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
        omega
  · exact sound T R hT hR U 3 3 (t3 3 le_rfl)
  · intro h
    refine h 6 (by norm_num) ((bits_lt 6 3 (by norm_num)).2 (by norm_num)) ?_
    rw [runbig V 6 (by rw [hVc]; norm_num), hVt]
    simp
