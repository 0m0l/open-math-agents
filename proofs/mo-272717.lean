import OMAStatements.S_mo_272717

-- Credit: @NotAnonymous33

/-!
# A counterexample to the one-sided random oracle hypothesis

Source: Alex Mennen, https://mathoverflow.net/questions/272717.
Class convention: Bennett and Gill (1981), p. 110.

The first class always consists of the empty language. The second contains
all cofinite languages. It also contains the empty language exactly when
a program can extract a stream that eventually avoids our diagonal predictions.

Prediction n runs the first component of n as a program on n, interpreting the
output as the code of an n-bit prefix. Every primitive recursive stream gets
hit at unbounded lengths. On the other hand the hit at each n costs no more
than one cylinder of size 2^(-n).

To turn the absence of hits into a uniform index, look for a hit beyond a
fixed cutoff by bounded simulation. At input t accept exactly when a hit
has become visible. A hit persists, so every such language is empty or
cofinite. This is why arbitrary relabeling of words preserves both classes.
-/

namespace OracleAnswer

open OMA.S_mo_272717 Denumerable Encodable Nat.Partrec.Code

section

open Nat.Partrec

/-- The first projection makes each program number recur at arbitrarily large lengths. -/
def guesser (n : ℕ) : Code := ofNat Code n.unpair.1

def hit (A : Tape) (n : ℕ) : Prop := encode (bits A n) ∈ eval (guesser n) n

def escapes (A : Tape) : Prop := ∃ k : ℕ, ∀ n ≥ k, ¬hit A n

def wide (L : Tape) : Prop := {n | L n = false}.Finite

def small (_ : Tape) : Set Tape := {blank}

def large (A : Tape) : Set Tape :=
  {L | wide L ∨ (L = blank ∧ ∃ B, Reads B A ∧ escapes B)}

lemma pr_bits {A : Tape} (hA : Primrec A) : Primrec (bits A) :=
  Primrec.list_range.list_map (Primrec.to₂ (hA.comp Primrec.snd))

lemma pr_run {F : Tape → Tape} (hf : Uniform F) {A : Tape} (ha : Primrec A) :
    Primrec (F A) := by
  induction hf generalizing A with
  | ident => exact ha
  | table size test hs ht => exact ht.comp (Primrec.id.pair ((pr_bits ha).comp hs))
  | compose _ _ ih jh => exact ih (jh ha)

lemma predicted {A : Tape} (ha : Primrec A) : ¬escapes A := by
  have hp : Computable (fun n => encode (bits A n)) :=
    (Primrec.encode.comp (pr_bits ha)).to_comp
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hp)
  rintro ⟨k,hk⟩
  apply hk (Nat.pair (encode c) k) (Nat.right_le_pair _ _)
  have hg : guesser (Nat.pair (encode c) k) = c := by simp [guesser]
  unfold hit
  rw [hg, hc]
  exact Part.mem_some _

theorem missing : ¬ small blank ⊆ large blank := by
  intro h
  have hb : blank ∈ large blank := h (Set.mem_singleton blank)
  rcases hb with hh | ⟨_,B,⟨F,u,rfl⟩,he⟩
  · have hfin : (Set.univ : Set ℕ).Finite := by simpa [wide, blank] using hh
    exact Set.infinite_univ hfin
  · exact predicted (pr_run u (Primrec.const false)) he

end

section

open Primrec Nat.Partrec

def detected (k : ℕ) (n : ℕ) (w : ℕ × List Bool) : Prop :=
  k ≤ n ∧ evaln w.1 (guesser n) n = some (encode (w.2.take n))

noncomputable def test (k : ℕ) (w : ℕ × List Bool) : Bool := by
  classical
  exact decide (∃ n ∈ List.range w.1, detected k n w)

noncomputable def flag (k : ℕ) (A : Tape) : Tape := fun t => test k (t, bits A t)

theorem pr_test (k : ℕ) : Primrec (test k) := by
  classical
  have hg : Primrec guesser := (Primrec.ofNat Code).comp (fst.comp unpair)
  have hd : PrimrecRel (detected k) := by
    change PrimrecPred (fun p : ℕ × ℕ × List Bool => k ≤ p.1 ∧
      evaln p.2.1 (guesser p.1) p.1 = some (encode (p.2.2.take p.1)))
    exact (nat_le.comp (const k) fst).and (Primrec.eq.comp
      (primrec_evaln.comp (((fst.comp snd).pair (hg.comp fst)).pair fst))
      (option_some.comp (Primrec.encode.comp (list_take.comp fst (snd.comp snd)))))
  exact (hd.exists_mem_list.comp (list_range.comp fst) Primrec.id).decide

theorem uniform_flag (k : ℕ) : Uniform (flag k) :=
  Uniform.table id (test k) Primrec.id (pr_test k)

theorem flag_iff (k : ℕ) (A : Tape) (t : ℕ) : flag k A t = true ↔
    ∃ n < t, k ≤ n ∧ evaln t (guesser n) n = some (encode (bits A n)) := by
  classical
  simp only [flag, test, decide_eq_true_eq, detected, List.mem_range]
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  have ht : (bits A t).take n = bits A n := by
    simp only [bits, ← List.map_take, List.take_range, min_eq_left hn.le]
  rw [ht]

lemma no_hit (k : ℕ) (A : Tape) (h : ∀ n ≥ k, ¬hit A n) : flag k A = blank := by
  funext t
  change flag k A t = false
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨n, _, hn, he⟩ := (flag_iff k A t).mp hf
  exact h n hn (evaln_sound he)

lemma got_hit {k n : ℕ} {A : Tape} (hn : k ≤ n) (he : hit A n) :
    wide (flag k A) := by
  obtain ⟨t,ht⟩ := evaln_complete.mp he
  apply (Set.finite_Iic (max n t)).subset
  intro x hx
  change flag k A x = false at hx
  change x ≤ max n t
  by_contra h
  have hlt : max n t < x := lt_of_not_ge h
  have ht' := (flag_iff k A x).mpr ⟨n, (max_lt_iff.mp hlt).1, hn,
    evaln_mono (max_lt_iff.mp hlt).2.le ht⟩
  simp [hx] at ht'

end

section

lemma pr_wide {L : Tape} (h : wide L) : Primrec L := by
  classical
  have ht : {i | L i = false}.Finite := h
  let s := ht.toFinset.toList
  have hp : PrimrecPred (fun n => ∃ a ∈ s, a = n) :=
    Primrec.eq.exists_mem_list.comp (Primrec.const s) Primrec.id
  refine (Primrec.ite hp (Primrec.const false) (Primrec.const true)).of_eq ?_
  intro n
  simp [s]

lemma fix_tape {L : Tape} (hl : Primrec L) : Uniform (fun _ => L) :=
  Uniform.table (fun _ => 0) (fun w => L w.1) (Primrec.const _) (hl.comp Primrec.fst)

def family : Set (Tape → Tape) :=
  {F | (∃ L, wide L ∧ F = fun _ => L) ∨
    ∃ (k : ℕ) (G : Tape → Tape), Uniform G ∧ F = flag k ∘ G}

lemma family_uniform : ∀ F ∈ family, Uniform F := by
  rintro F (⟨L,h,rfl⟩ | ⟨k,G,hg,rfl⟩)
  · exact fix_tape (pr_wide h)
  · exact (uniform_flag k).compose hg

lemma family_image (A : Tape) : large A = (fun F => F A) '' family := by
  classical
  ext L
  constructor
  · rintro (hw | ⟨rfl,B,⟨G,hg,rfl⟩,k,hk⟩)
    · exact ⟨fun _ => L, Or.inl ⟨L, hw, rfl⟩, rfl⟩
    · exact ⟨flag k ∘ G, Or.inr ⟨k,G,hg,rfl⟩, no_hit k (G A) hk⟩
  · rintro ⟨F,(⟨M,hw,rfl⟩ | ⟨k,G,hg,rfl⟩),rfl⟩
    · exact Or.inl hw
    · by_cases h : ∀ n ≥ k, ¬ hit (G A) n
      · exact Or.inr ⟨no_hit k (G A) h, G A, ⟨G,hg,rfl⟩, k,h⟩
      · obtain ⟨n,h⟩ := not_forall.mp h
        obtain ⟨hn,he⟩ := Classical.not_imp.mp h
        exact Or.inl (got_hit hn (not_not.mp he))

lemma perm_blank (L : Tape) (e : Equiv.Perm ℕ) : L = blank ↔ L ∘ e = blank := by
  constructor
  · rintro rfl; rfl
  · intro h
    funext n
    obtain ⟨m,rfl⟩ := e.surjective n
    exact congrFun h m

lemma perm_wide (L : Tape) (e : Equiv.Perm ℕ) : wide L ↔ wide (L ∘ e) := by
  change {i | L i = false}.Finite ↔ (e ⁻¹' {i | L i = false}).Finite
  exact ⟨fun h => h.preimage e.injective.injOn, fun h => h.of_preimage e.surjective⟩

lemma transport {A B : Tape} (hab : Reads A B) : large A ⊆ large B := by
  rintro L (h | ⟨he,X,⟨F,hf,rfl⟩,hx⟩)
  · exact Or.inl h
  · obtain ⟨G,hg,rfl⟩ := hab
    exact Or.inr ⟨he, F (G B), ⟨F ∘ G,hf.compose hg,rfl⟩,hx⟩

theorem small_ok : Acceptable small := by
  refine ⟨⟨{fun _ => blank}, ?_, ?_⟩, ?_, fun _ _ _ _ => rfl⟩
  · intro F h
    obtain rfl := Set.mem_singleton_iff.mp h
    exact fix_tape (Primrec.const false)
  · intro A
    simp [small]
  · exact fun _ => perm_blank

theorem large_ok : Acceptable large := by
  refine ⟨⟨family, family_uniform, family_image⟩, ?_,
    fun _ _ h g => Set.Subset.antisymm (transport h) (transport g)⟩
  intro A L e
  simp only [large, Set.mem_ofPred_eq, perm_wide L e, perm_blank L e]

end

section

/-- Each length admits at most one correctly guessed prefix, regardless
of how many oracles extend it. -/
lemma one_word (n : ℕ) : ∃ w : List Bool, w.length = n ∧ ∀ A, hit A n → bits A n = w := by
  classical
  by_cases h : ∃ A, hit A n
  · obtain ⟨B,hB⟩ := h
    refine ⟨bits B n, by simp [bits], fun A hA => ?_⟩
    exact encode_injective (Part.mem_unique hA hB)
  · refine ⟨bits blank n, by simp [bits], fun A hA => ?_⟩
    exact (h ⟨A,hA⟩).elim

lemma half_sum (k N : ℕ) :
    (∑ i ∈ Finset.range N, (1/2 : ℚ) ^ (k+1+i)) + (1/2 : ℚ) ^ (k+N) =
      (1/2 : ℚ) ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

theorem inclusion : AlmostSure (fun A => small A ⊆ large A) := by
  intro k
  let w : ℕ → List Bool := fun n => (one_word n).choose
  have hw (n : ℕ) : (w n).length = n := (one_word n).choose_spec.1
  have hit_eq (n : ℕ) (A : Tape) : hit A n → bits A n = w n := (one_word n).choose_spec.2 A
  refine ⟨fun i => w (k+1+i), ?_, ?_⟩
  · intro A bad
    by_contra cnt
    apply bad
    intro L hL
    refine Or.inr ⟨Set.mem_singleton_iff.mp hL, A, ⟨id,Uniform.ident,rfl⟩, k+1, ?_⟩
    intro n hn hc
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    apply cnt
    exact ⟨i, by rw [hw]; exact hit_eq _ A hc⟩
  · intro N
    simp only [hw]
    have hpos : 0 ≤ (1/2 : ℚ) ^ (k + N) := pow_nonneg (by norm_num) _
    exact (le_add_of_nonneg_right hpos).trans_eq (half_sum k N)

end

end OracleAnswer

theorem OMA.solution : type_of% @OMA.S_mo_272717.main := by
  exact ⟨OracleAnswer.small, OracleAnswer.large, OracleAnswer.small_ok,
    OracleAnswer.large_ok, OracleAnswer.inclusion, OracleAnswer.missing⟩
