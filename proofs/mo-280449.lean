import OMAStatements.S_mo_280449

/-!
Source: https://mathoverflow.net/questions/280449
Credit: @yuanli19960805

Start with arbitrary fundamental sequences at all countable limits. Spread
the sequence at CK out to a cofinal sequence t of limits with a gap of at
least ω after each term. At t(n), replace the first n+1 entries by the
ordinals 0 through n. A strictly increasing sequence of ordinals dominates
the identity on ℕ, so this change preserves strict increase and cofinality.
Consequently the descent at input n is CK, then t(n), then n. Finite
levels admit an explicit uniform computable upper bound via Ackermann.

For the opposite behavior keep every lower choice fixed. Take a spaced
sequence of limits again and add g(n) to its nth term. The gaps keep the
sequence strictly increasing, and the added successor steps increase the
output by at least g(n) for positive input. The two resulting hierarchies
agree throughout the recursive ordinals. No assertion about a specified
notation system with stronger coherence requirements is intended.
-/

namespace OMA.P_mo_280449
open OMA.S_mo_280449 Order Set Ordinal Function
open scoped Cardinal Ordinal
noncomputable section

private theorem below (c : Nat.Partrec.Code) (n : ℕ) : withTails c n < CK := by
  exact (lt_add_of_pos_right _ omega0_pos).trans_le
    (Ordinal.le_iSup (fun i : Nat.Partrec.Code × ℕ => withTails i.1 i.2) (c, n+1))

private theorem tailSmall (c : Nat.Partrec.Code) (n : ℕ) : (withTails c n).card ≤ ℵ₀ := by
  induction n with
  | zero =>
    rw [withTails]
    unfold programType
    dsimp only
    split
    · rw [card_type, Cardinal.mk_nat]
    · rw [card_zero]
      exact zero_le
  | succ n ih =>
    rw [withTails, card_add, card_omega0]
    exact (add_le_add_left ih ℵ₀).trans_eq Cardinal.aleph0_add_aleph0

private theorem smallCK : CK.card ≤ ℵ₀ :=
  Ordinal.card_iSup_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    fun i => tailSmall i.1 i.2

private theorem closedCK (a : Ordinal.{0}) (ha : a < CK) : a + ω < CK := by
  unfold CK at ha
  obtain ⟨⟨c,n⟩, hn⟩ := Ordinal.lt_iSup_iff.mp ha
  exact (add_le_add_left hn.le ω).trans_lt (below c (n+1))

private theorem limitCK : IsSuccLimit CK := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨ne_of_gt ((zero_le).trans_lt
    (below Nat.Partrec.Code.zero 0)), isSuccPrelimit_of_succ_lt ?_⟩
  intro a ha
  rw [succ_eq_add_one]
  exact (add_lt_add_right one_lt_omega0 a).trans (closedCK a ha)

private theorem dominatesBB : Dominates BB := by
  intro f hf
  have hc : Computable (fun n => f n + 1) :=
    Primrec.nat_add.to_comp.comp hf (Computable.const 1)
  obtain ⟨c, he⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc)
  refine ⟨Encodable.encode c, fun n hn => ?_⟩
  have h : output c n = f n + 1 := by
    unfold output
    rw [he]
    simp
  have hi : Encodable.encode c ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  have hh := Finset.le_sup (f := fun i => output (Denumerable.ofNat Nat.Partrec.Code i) n) hi
  rw [Denumerable.ofNat_encode, h] at hh
  exact hh

private theorem ladderExists (a : Ordinal.{0}) (ha : IsSuccLimit a)
    (hc : a.card ≤ ℵ₀) : ∃ d, Ladder a d := by
  have hcof : a.cof = ℵ₀ :=
    le_antisymm ((cof_le_card a).trans hc) (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr ha))
  obtain ⟨f, hf⟩ := exists_isFundamentalSeq (o := a) (a := ω)
    (by rw [hcof, Cardinal.ord_aleph0])
  let j : ℕ → Iio (ω : Ordinal.{0}) := fun n => ⟨n,natCast_lt_omega0 n⟩
  refine ⟨fun n => (f (j n)).1, ?_, fun n => (f (j n)).2, ?_⟩
  · intro m n h
    exact hf.strictMono (show j m < j n from (Nat.cast_lt (α := Ordinal.{0})).mpr h)
  · intro b hb
    obtain ⟨_, ⟨i,rfl⟩,hi⟩ := hf.isCofinal_range (⟨b,hb⟩ : Iio a)
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp i.2
    have he : i = j n := Subtype.ext hn
    rw [he] at hi
    exact ⟨n, hi⟩

private theorem baseExists : ∃ s, Good s := by
  classical
  let s : SystemOfSequences := fun a =>
    if h : IsSuccLimit a ∧ a.card ≤ ℵ₀ then (ladderExists a h.1 h.2).choose else fun _ => 0
  refine ⟨s, ?_⟩
  intro a ha hc
  dsimp only [s]
  rw [dif_pos (And.intro ha hc)]
  exact (ladderExists a ha hc).choose_spec

private def finiteStart (k : ℕ) (d : ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if n ≤ k then n else d n

private theorem ladderPrefix {a : Ordinal.{0}} {d : ℕ → Ordinal.{0}}
    (h : Ladder a d) (k : ℕ) : Ladder a (finiteStart k d) := by
  have hmin (n : ℕ) : (n : Ordinal.{0}) ≤ d n := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact zero_le
    | succ n ih =>
      rw [Nat.cast_succ, ← succ_eq_add_one, succ_le_iff]
      exact ih.trans_lt (h.1 (Nat.lt_succ_self _))
  have hle (n : ℕ) : finiteStart k d n ≤ d n := by
    unfold finiteStart
    split
    · exact hmin _
    · exact le_rfl
  refine ⟨strictMono_nat_of_lt_succ ?_, fun n => (hle n).trans_lt (h.2.1 n), ?_⟩
  · intro n
    by_cases hn : n+1 ≤ k
    · simp only [finiteStart, if_pos hn, if_pos (show n ≤ k by omega)]
      exact Nat.cast_lt.mpr n.lt_succ_self
    · rw [show finiteStart k d (n+1) = d (n+1) from if_neg hn]
      exact (hle n).trans_lt (h.1 n.lt_succ_self)
  · intro b hb
    obtain ⟨n,hn⟩ := h.2.2 b hb
    refine ⟨max n (k+1), ?_⟩
    rw [finiteStart, if_neg (show ¬ max n (k+1) ≤ k by omega)]
    exact hn.trans (h.1.monotone (le_max_left _ _))

private def spread (d : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => d 0 + ω
  | n+1 => max (d (n+1)) (spread d n) + ω

private theorem spaced {d : ℕ → Ordinal.{0}} (hd : Ladder CK d) :
    Ladder CK (spread d) ∧ (∀ n, IsSuccLimit (spread d n)) ∧
    (∀ n, spread d n + ω ≤ spread d (n+1)) := by
  have hgap (n : ℕ) : spread d n + ω ≤ spread d (n+1) := by
    rw [spread]
    exact add_le_add_left (le_max_right _ _) _
  refine ⟨⟨strictMono_nat_of_lt_succ (fun n =>
    (lt_add_of_pos_right _ omega0_pos).trans_le (hgap n)), ?_, ?_⟩, ?_, hgap⟩
  · intro n
    induction n with
    | zero => exact closedCK _ (hd.2.1 0)
    | succ n ih => exact closedCK _ (max_lt (hd.2.1 _) ih)
  · intro b hb
    obtain ⟨n, hn⟩ := hd.2.2 b hb
    refine ⟨n,hn.trans ?_⟩
    cases n with
    | zero => exact (lt_add_of_pos_right _ omega0_pos).le
    | succ n =>
      exact (le_max_left _ _).trans (lt_add_of_pos_right _ omega0_pos).le
  · intro n
    cases n <;> exact isSuccLimit_add _ isSuccLimit_omega0

private theorem fZero (s : SystemOfSequences) (n : ℕ) : F s 0 n = n+1 := by
  unfold F
  rw [limitRecOn_zero]

private theorem fSucc (s : SystemOfSequences) (a : Ordinal.{0}) (n : ℕ) :
    F s (a+1) n = (F s a)^[n+1] n := by
  unfold F
  rw [limitRecOn_add_one]

private theorem equations {s : SystemOfSequences} (hs : Good s) : Hierarchy s := by
  refine ⟨hs, fZero s, fSucc s, ?_⟩
  intro a ha hc n
  unfold F
  rw [limitRecOn_limit _ _ _ _ ha, dif_pos ((hs a ha hc).2.1 n)]

private theorem iterateLower {f : ℕ → ℕ} (h : ∀ n, n < f n) (n k : ℕ) :
    n + k ≤ f^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (h _))

private theorem grows (s : SystemOfSequences) (a : Ordinal.{0}) : ∀ n, n < F s a n := by
  induction a using Ordinal.limitRecOn with
  | zero => intro n; rw [fZero]; exact n.lt_succ_self
  | add_one a ih =>
    intro n
    rw [fSucc]
    exact (Nat.lt_add_of_pos_right n.succ_pos).trans_le (iterateLower ih n (n+1))
  | limit a ha ih =>
    intro n
    unfold F
    rw [limitRecOn_limit _ _ _ _ ha]
    split
    · exact ih _ (by assumption) n
    · exact n.lt_succ_self

private theorem high (s : SystemOfSequences) (a : Ordinal.{0}) (n : ℕ)
    (hn : 0 < n) (k : ℕ) : n+1+k ≤ F s (a + k) n := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero a]
    exact grows s a n
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc a, fSucc, iterate_succ_apply]
    have h := iterateLower (grows s (a+k)) (F s (a+k) n) n
    exact (Nat.add_le_add ih (show 1 ≤ n from hn)).trans h

private theorem iterateUpper {f : ℕ → ℕ} {k : ℕ} (hf : ∀ n, f n ≤ ack k n) (n i : ℕ) :
    f^[i] n ≤ ack (k+1) (n+i) := by
  induction i with
  | zero => exact (lt_ack_right _ _).le
  | succ i ih =>
    rw [iterate_succ_apply', ← Nat.add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right k ih)

private theorem finiteUpper (s : SystemOfSequences) (m n : ℕ) :
    F s m n ≤ ack (5*m) n := by
  induction m generalizing n with
  | zero => rw [Nat.cast_zero, Nat.mul_zero, fZero, ack_zero]
  | succ m ih =>
    rw [Nat.cast_succ, fSucc]
    have h : n + (n+1) ≤ (n+1)^2 := by
      rw [pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    refine (iterateUpper ih n (n+1)).trans ((ack_mono_right _ h).trans ?_)
    rw [show 5 * m.succ = 5*m+1+4 by omega]
    exact (ack_add_one_sq_lt_ack_add_four _ n).le

private theorem finiteComputable : Computable (fun n => ack (5*n) n) :=
  computable₂_ack.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id).to_comp Computable.id

/-- Changing the sequence at the top does not alter any earlier function. -/
private theorem sameBelow {s r : SystemOfSequences} (hs : Hierarchy s) (hr : Hierarchy r)
    (he : ∀ a, a ≠ CK → s a = r a) (a : Ordinal.{0}) (ha : a < CK) :
    F s a = F r a := by
  induction a using Ordinal.limitRecOn with
  | zero => funext n; rw [fZero, fZero]
  | add_one a ih =>
    have h := (lt_add_of_pos_right a one_pos).trans ha
    funext n
    rw [fSucc, fSucc, ih h]
  | limit a h ih =>
    have hc := (card_le_card ha.le).trans smallCK
    funext n
    have hlt := (hs.1 a h hc).2.1 n
    rw [hs.2.2.2 a h hc, hr.2.2.2 a h hc, ih _ hlt (hlt.trans ha), he a ha.ne]

private theorem slowSystem :
    ∃ s, Hierarchy s ∧ ∀ n : ℕ, F s CK n = F s n n := by
  classical
  obtain ⟨base,hb⟩ := baseExists
  let t := spread (base CK)
  obtain ⟨ht, hl, _⟩ := spaced (hb CK limitCK smallCK)
  let s : SystemOfSequences := fun a =>
    if a = CK then t else finiteStart (invFun t a) (base a)
  have hs : Good s := by
    intro a ha hc
    by_cases h : a = CK
    · subst a
      simpa only [s, if_true] using ht
    · simpa only [s, if_neg h] using ladderPrefix (hb a ha hc) (invFun t a)
  have H := equations hs
  refine ⟨s, H, fun n => ?_⟩
  have hlt : t n < CK := ht.2.1 n
  have hinv : invFun t (t n) = n := leftInverse_invFun ht.1.injective n
  have hC : s CK = t := if_pos rfl
  have ht' : s (t n) n = n := by
    simp only [s, if_neg hlt.ne, hinv, finiteStart, if_pos le_rfl]
  rw [H.2.2.2 CK limitCK smallCK, hC,
    H.2.2.2 (t n) (hl n) ((card_le_card hlt.le).trans smallCK), ht']

private theorem fastSystem {s : SystemOfSequences} (hs : Hierarchy s) (g : ℕ → ℕ) :
    ∃ r, Hierarchy r ∧ (∀ a, a ≠ CK → s a = r a) ∧ (∀ a < CK, F s a = F r a) ∧
      ∀ n : ℕ, 0 < n → g n < F r CK n := by
  classical
  let t := spread (s CK)
  obtain ⟨ht, _, hgap⟩ := spaced (hs.1 CK limitCK smallCK)
  let u : ℕ → Ordinal.{0} := fun n => t n + g n
  have hlo (n : ℕ) : t n ≤ u n := le_add_right le_rfl
  have hup (n : ℕ) : u n < t n + ω := add_lt_add_right (natCast_lt_omega0 _) _
  have hu : Ladder CK u := by
    refine ⟨strictMono_nat_of_lt_succ ?_, fun n =>
      (hup n).trans (closedCK _ (ht.2.1 n)), ?_⟩
    · intro n
      exact (hup n).trans_le ((hgap n).trans (hlo _))
    · intro b hb
      obtain ⟨n, hn⟩ := ht.2.2 b hb
      exact ⟨n, hn.trans (hlo n)⟩
  let r : SystemOfSequences := fun a => if a = CK then u else s a
  have hrCK : r CK = u := if_pos rfl
  have he (a) (ha : a ≠ CK) : s a = r a := (if_neg ha).symm
  have hr : Good r := by
    intro a ha hc
    by_cases h : a = CK
    · subst a
      rw [hrCK]
      exact hu
    · rw [← he a h]
      exact hs.1 a ha hc
  have H := equations hr
  refine ⟨r, H, he, sameBelow hs H he, ?_⟩
  intro n hn
  rw [H.2.2.2 CK limitCK smallCK, hrCK]
  exact lt_of_lt_of_le (show g n < n+1+g n by omega) (high r (t n) n hn (g n))

end
end OMA.P_mo_280449

open OMA.P_mo_280449 OMA.S_mo_280449 Ordinal
open scoped Cardinal Ordinal

theorem OMA.solution : type_of% @OMA.S_mo_280449.main := by
  have hc : (CK + ω).card ≤ ℵ₀ := by
    rw [card_add, card_omega0]
    exact (add_le_add_left smallCK ℵ₀).trans_eq Cardinal.aleph0_add_aleph0
  obtain ⟨s, hs, hd⟩ := slowSystem
  have hl (n : ℕ) : F s CK n ≤ ack (5*n) n := (hd n).trans_le (finiteUpper s n n)
  refine ⟨below, limitCK, smallCK, lt_add_of_pos_right _ omega0_pos, hc, dominatesBB,
    s, hs, fun n => ⟨hd n, hl n⟩, ?_, fastSystem hs⟩
  intro b hb
  obtain ⟨N,hN⟩ := hb _ finiteComputable
  exact ⟨N, fun n hn => (hl n).trans_lt (hN n hn)⟩
