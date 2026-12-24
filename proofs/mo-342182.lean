import OMAStatements.S_mo_342182

open Set Order OMA.S_mo_342182 TopologicalSpace
open scoped Ordinal Cardinal

namespace BMCounter

section
variable {L : Type} [LinearOrder L]

lemma limitCount (big : Cardinal.aleph0 < Order.cof L) {s : Set L} (hs : s.Countable) : BddAbove s := by
  apply BddAbove.of_not_isCofinal
  intro h
  exact big.not_ge ((Order.cof_le h).trans (Cardinal.le_aleph0_iff_set_countable.2 hs))

lemma belowLub {s : Set L} {d a : L} (hd : IsLUB s d) (ha : a < d) : ∃ b ∈ s, a < b := by
  by_contra! h
  exact ha.not_ge (hd.2 h)

variable [WellFoundedLT L]

lemma lubExists {s : Set L} (hs : BddAbove s) : ∃ a, IsLUB s a := by
  obtain ⟨a, ha, hm⟩ := wellFounded_lt.has_min (upperBounds s) hs
  exact ⟨a, ha, fun b hb => le_of_not_gt (hm b hb)⟩
end

section
variable {L : Type} [LinearOrder L] [NoMaxOrder L]

lemma tailClub (b : L) : IsClub (Ioi b) := by
  refine ⟨?_, ?_⟩
  · intro s hs hne _ a ha
    obtain ⟨z, hz⟩ := hne
    exact (hs hz).trans_le (ha.1 hz)
  · intro a
    obtain ⟨c, hc⟩ := exists_gt (max a b)
    exact ⟨c, (le_max_right a b).trans_lt hc, (le_max_left a b).trans hc.le⟩

lemma smallClosed (small : ∀ a : L, (Iio a).Countable) (a : L) : (Iic a).Countable := by
  obtain ⟨b, hb⟩ := exists_gt a
  exact (small b).mono (fun _ h => h.trans_lt hb)

variable [WellFoundedLT L]

lemma clubClosure (z : L) (big : Cardinal.aleph0 < Order.cof L) (E : L → Set L)
    (hm : Monotone E) (hE : ∀ a, (E a).Countable) : IsClub {d | z < d ∧ ∀ a < d, E a ⊆ Iio d} := by
  classical
  refine ⟨?_, ?_⟩
  · intro s hs hne _ d hd
    obtain ⟨b, hb⟩ := hne
    refine ⟨(hs hb).1.trans_le (hd.1 hb), ?_⟩
    intro a ha b' hb'
    obtain ⟨c, hc, hac⟩ := belowLub hd ha
    exact ((hs hc).2 a hac hb').trans_le (hd.1 hc)
  · intro a
    have hstep (b : L) : ∃ c, b < c ∧ E b ⊆ Iio c := by
      obtain ⟨d, hd⟩ := limitCount big (hE b)
      obtain ⟨c, hc⟩ := exists_gt (max b d)
      exact ⟨c, (le_max_left ..).trans_lt hc, fun x hx => ((hd hx).trans (le_max_right ..)).trans_lt hc⟩
    choose step hstep using hstep
    let f : ℕ → L := Nat.rec (max a z) (fun _ x => step x)
    obtain ⟨d, hd⟩ := lubExists (limitCount big (countable_range f))
    refine ⟨d, ⟨(le_max_right a z).trans_lt ((hstep (f 0)).1.trans_le (hd.1 (mem_range_self 1))), ?_⟩,
      (le_max_left a z).trans (hd.1 (mem_range_self 0))⟩
    intro b hb x hx
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := belowLub hd hb
    exact ((hstep (f n)).2 (hm hn.le hx)).trans_le (hd.1 (mem_range_self (n+1)))

variable [OrderBot L]

-- A single column of the Ulam matrix gives a regressive rank with stationary tails.
lemma rankExists (big : Cardinal.aleph0 < Order.cof L) (small : ∀ a : L, (Iio a).Countable) :
    ∃ r : L → L, (∀ a, r a = ⊥ ∨ r a < a) ∧ ∀ b, IsStationary {a | b < r a} := by
  classical
  have he (a : L) : ∃ e : Iio a → ℕ, Function.Injective e := by
    let : Countable (Iio a) := (small a).to_subtype
    exact exists_injective_nat (Iio a)
  choose e he using he
  let C (b : L) (n : ℕ) : Set L := {a | ∃ h : b < a, e a ⟨b, h⟩ = n}
  have hC (b : L) : ∃ n, IsStationary (C b n) := by
    apply (isStationary_iUnion_iff_of_countable (f := C b) big.ne').1
    have eq : (⋃ n, C b n) = Ioi b := by
      ext a
      simp only [mem_iUnion, C, mem_ofPred_eq, mem_Ioi]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    rw [eq]
    exact (tailClub b).isStationary big.ne'
  choose k hk using hC
  have hf : ∃ n : ℕ, IsStationary {b : L | k b = n} := by
    apply (isStationary_iUnion_iff_of_countable (f := fun n => {b : L | k b = n}) big.ne').1
    have eq : (⋃ n, {b : L | k b = n}) = univ := by ext; simp
    rw [eq]
    exact IsStationary.univ
  obtain ⟨n, hn⟩ := hf
  let r (a : L) : L := if h : ∃ b : Iio a, e a b = n then h.choose.val else ⊥
  have hval (a : L) (b : Iio a) (hb : e a b = n) : r a = b.val := by
    have h : ∃ b : Iio a, e a b = n := ⟨b, hb⟩
    dsimp [r]
    rw [dif_pos h, he a (h.choose_spec.trans hb.symm)]
  refine ⟨r, fun a => ?_, fun b => ?_⟩
  · unfold r
    split
    · rename_i h
      exact Or.inr h.choose.property
    · exact Or.inl rfl
  · obtain ⟨b', hb', hz⟩ := hn (tailClub b)
    refine (hk b').mono ?_
    rintro a ⟨ha, ha'⟩
    change b < r a
    rw [hval a ⟨b', ha⟩ (ha'.trans hb')]
    exact hz
end

universe v w
section
variable {L : Type} [LinearOrder L]

abbrev Fiber (S : Set L) := ULift.{v} {f : ℕ → L // ∃ a ∈ S, IsLUB (range f) a}
def raw {S : Set L} (x : Fiber S) : ℕ → L := x.down.val
local instance discreteOrd : TopologicalSpace L := ⊥
local instance : DiscreteTopology L := ⟨rfl⟩
instance fiberTopo (S : Set L) : TopologicalSpace (Fiber S) :=
  TopologicalSpace.induced (raw (S := S)) Pi.topologicalSpace

def pre {S : Set L} (k : ℕ) (f : ℕ → L) : Set (Fiber S) := {x | ∀ n < k, raw x n = f n}

lemma rawCont {S : Set L} (n : ℕ) : Continuous (fun x : Fiber S => raw x n) :=
  (continuous_apply n).comp continuous_induced_dom

lemma preOpen {S : Set L} (k : ℕ) (f : ℕ → L) : IsOpen (pre (S := S) k f) := by
  have h : pre (S := S) k f = ⋂ n : Fin k, (fun x => raw x n) ⁻¹' {f n} := by
    ext x
    exact ⟨fun hx => mem_iInter.2 fun n => hx n n.isLt, fun hx n hn => mem_iInter.1 hx ⟨n, hn⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun n => (isOpen_discrete _).preimage (rawCont n)

lemma preBasis {S : Set L} {U : Set (Fiber S)} (hU : IsOpen U) {x : Fiber S} (hx : x ∈ U) :
    ∃ k, pre k (raw x) ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hV (raw x) hx
  refine ⟨s.sup id + 1, fun y hy => hsub ?_⟩
  intro n hn
  rw [hy n (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))]
  exact (hu n hn).2

lemma extTail {S : Set L} (hS : IsCofinal S) (k : ℕ) (f : ℕ → L) (b : L) :
    ∃ y : Fiber S, y ∈ pre k f ∧ b ≤ raw y k := by
  classical
  obtain ⟨a, ha, hba⟩ := hS (max b (Finset.sup' (Finset.range (k+1)) (by simp) f))
  let g n := if n < k then f n else a
  have hk : g k = a := by simp [g]
  have hg : IsLUB (range g) a := by
    refine ⟨?_, fun c hc => hk ▸ hc (mem_range_self k)⟩
    rintro _ ⟨n, rfl⟩
    dsimp [g]
    split
    · rename_i h
      exact (Finset.le_sup' f (Finset.mem_range.2 (Nat.lt_succ_of_lt h))).trans ((le_max_right _ _).trans hba)
    · exact le_rfl
  refine ⟨⟨⟨g, a, ha, hg⟩⟩, ?_, ?_⟩
  · intro n hn
    exact if_pos hn
  · change b ≤ g k
    rw [hk]
    exact (le_max_left _ _).trans hba

variable {J : Type w} {S : J → Set L}

abbrev ProdSpace (S : J → Set L) := ∀ j, Fiber.{v} (S j)

abbrev Box (S : J → Set L) : TopologicalSpace (ProdSpace.{v} S) :=
  boxTopology (X := fun j => Fiber.{v} (S j)) (fun j => fiberTopo (S j))

abbrev Prefix (J : Type*) (L : Type*) := J → ℕ × (ℕ → L)
def cyl (p : Prefix J L) : Set (ProdSpace.{v} S) := {x | ∀ j, x j ∈ pre (p j).1 (p j).2}

def carried {Y : Type*} {t : TopologicalSpace Y} (A : BMMove t) : Set Y := @Opens.carrier Y t A.1

lemma boxBasic : @IsTopologicalBasis (ProdSpace.{v} S) (Box S)
    (range fun U : ∀ j, Opens (Fiber.{v} (S j)) => univ.pi (fun j => (U j).carrier)) := by
  let R := range fun U : ∀ j, Opens (Fiber.{v} (S j)) => univ.pi (fun j => (U j).carrier)
  have h0 : (univ : Set (ProdSpace.{v} S)) ∈ R := by
    refine ⟨fun j => ⟨univ, isOpen_univ⟩, ?_⟩
    ext x
    simp [Set.pi]
  have h1 : ∀ ⦃s⦄, s ∈ R → ∀ ⦃t⦄, t ∈ R → s ∩ t ∈ R := by
    rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
    refine ⟨fun j => ⟨(U j).carrier ∩ (V j).carrier, (U j).isOpen.inter (V j).isOpen⟩, ?_⟩
    ext x
    simp only [mem_pi, mem_univ, true_implies, mem_inter_iff, forall_and]
  simpa only [insert_eq_of_mem h0] using
    (@isTopologicalBasis_of_subbasis_of_inter _ (Box S) R rfl h1)

lemma cylOpen (p : Prefix J L) : @IsOpen (ProdSpace.{v} S) (Box S) (cyl p) := by
  apply GenerateOpen.basic
  refine ⟨fun j => ⟨pre (p j).1 (p j).2, preOpen _ _⟩, ?_⟩
  ext x
  simp [cyl, Set.pi]

lemma boxReply [NoMaxOrder L] (hS : ∀ j, IsCofinal (S j))
    (A : @BMMove (ProdSpace.{v} S) (Box S)) (b : L) :
    ∃ p : Prefix J L, (cyl (S := S) p : Set (ProdSpace.{v} S)).Nonempty ∧ cyl (S := S) p ⊆ carried A ∧
      ∀ j, ∃ k < (p j).1, b < (p j).2 k := by
  classical
  let : TopologicalSpace (ProdSpace.{v} S) := Box S
  obtain ⟨x, hx⟩ := A.2
  obtain ⟨_, ⟨U, rfl⟩, hU, hsub⟩ := (boxBasic (S := S)).isOpen_iff.1 A.1.isOpen x hx
  have hpre (j : J) : ∃ k, pre k (raw (x j)) ⊆ (U j).carrier :=
    preBasis (U j).isOpen (hU j (mem_univ j))
  choose k hk using hpre
  obtain ⟨b', hb'⟩ := exists_gt b
  choose y hy hb using fun j => extTail (hS j) (k j) (raw (x j)) b'
  refine ⟨fun j => (k j + 1, raw (y j)), ⟨y, fun j n hn => rfl⟩, ?_, ?_⟩
  · intro z hz
    apply hsub
    intro j _
    apply hk j
    intro n hn
    exact (hz j n (Nat.lt_succ_of_lt hn)).trans (hy j n hn)
  · exact fun j => ⟨k j, Nat.lt_succ_self _, hb'.trans_le (hb j)⟩

variable {I : Type w} {S' : I → Set L}

def eval (x : ProdSpace S') (i : I) (n : ℕ) := raw (x i) n

lemma evCont (i : I) (n : ℕ) : Continuous (fun x : ProdSpace S' => eval x i n) :=
  (rawCont n).comp (continuous_apply i)

lemma bump [NoMaxOrder L] (hS : ∀ i, IsCofinal (S' i)) {U : Set (ProdSpace S')}
    (hU : IsOpen U) (hUne : U.Nonempty) (i : I) (a : L) : ∃ x ∈ U, ∃ k, a < eval x i k := by
  classical
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.1 hU x hx
  let O : Set (Fiber (S' i)) := if i ∈ s then V i else univ
  have ho : IsOpen O ∧ x i ∈ O := by
    dsimp [O]
    split
    · exact hV _ ‹_›
    · exact ⟨isOpen_univ, mem_univ _⟩
  obtain ⟨k, hk⟩ := preBasis ho.1 ho.2
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨y, hy, hay⟩ := extTail (hS i) k (raw (x i)) a'
  refine ⟨Function.update x i y, hsub ?_, k, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      have hh : i ∈ s := hj
      simpa [O, hh] using hk hy
    · simpa [Function.update_of_ne hji] using (hV j hj).2
  · simpa [eval] using ha'.trans_le hay

def test (i₀ : I) (p q : L → I) (n k : ℕ) : Set (ProdSpace S') :=
  {x | ∃ l, eval x (p (eval x i₀ n)) k < eval x (q (eval x i₀ n)) l}

lemma testOpen (i₀ : I) (p q : L → I) (n k : ℕ) : IsOpen (test (S' := S') i₀ p q n k) := by
  have eq : test (S' := S') i₀ p q n k = ⋃ a : L, ⋃ l : ℕ,
      (fun x => eval x i₀ n) ⁻¹' {a} ∩ {x | eval x (p a) k < eval x (q a) l} := by
    ext x
    simp only [test, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨l, hl⟩ => ⟨_, l, rfl, hl⟩, fun ⟨a, l, h, hl⟩ => ⟨l, h.symm ▸ hl⟩⟩
  rw [eq]
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro l
  exact ((isOpen_discrete _).preimage (evCont i₀ n)).inter
    ((isOpen_discrete {p : L × L | p.1 < p.2}).preimage ((evCont (p a) k).prodMk (evCont (q a) l)))

lemma testDense [NoMaxOrder L] (hS : ∀ i, IsCofinal (S' i)) (i₀ : I) (p q : L → I) (n k : ℕ) :
    Dense (test (S' := S') i₀ p q n k) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  let a := eval x i₀ n
  let b := eval x (p a) k
  let V : Set (ProdSpace S') := U ∩ (((fun x => eval x i₀ n) ⁻¹' {a}) ∩ ((fun x => eval x (p a) k) ⁻¹' {b}))
  have hV : IsOpen V := hU.inter (((isOpen_discrete _).preimage (evCont i₀ n)).inter
    ((isOpen_discrete _).preimage (evCont (p a) k)))
  obtain ⟨y, hy, l, hl⟩ := bump hS hV ⟨x, hx, rfl, rfl⟩ (q a) b
  have hya : eval y i₀ n = a := hy.2.1
  have hyb : eval y (p a) k = b := hy.2.2
  have hyt : y ∈ test (S' := S') i₀ p q n k := ⟨l, by rwa [hya, hyb]⟩
  exact ⟨y, hy.1, hyt⟩
end

section
variable {L M : Type*}

def hist (step : (n : ℕ) → (Fin n → M) → L → M) (b : ℕ → L) : (n : ℕ) → Fin n → M
  | 0 => Fin.elim0
  | n+1 => Fin.snoc (hist step b n) (step n (hist step b n) (b n))

def play (step : (n : ℕ) → (Fin n → M) → L → M) (b : ℕ → L) (n : ℕ) : M :=
  step n (hist step b n) (b n)

lemma histPlay (step : (n : ℕ) → (Fin n → M) → L → M) (b : ℕ → L) (n : ℕ) (i : Fin n) :
    hist step b n i = play step b i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hist, play]
    · simpa [hist] using ih j

lemma histCongr (step : (n : ℕ) → (Fin n → M) → L → M) (b c : ℕ → L) (n : ℕ)
    (h : ∀ k < n, b k = c k) : hist step b n = hist step c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    simp [hist, hh, h n (Nat.lt_succ_self n)]
end

section
variable {L : Type} {J : Type w} [LinearOrder L] [WellFoundedLT L] [OrderBot L] [NoMaxOrder L]

-- Close an ordinal under all moves arising from finite histories of ordinal bounds.
set_option maxHeartbeats 3000000 in
lemma boxLose [Countable J] (S : J → Set L) (big : Cardinal.aleph0 < Order.cof L)
    (small : ∀ a : L, (Iio a).Countable) (hS : ∀ j, IsCofinal (S j))
    (hs : IsStationary {a | ∀ j, a ∈ S j}) :
    ¬ @BMPlayerIHasWinningStrategy (ProdSpace.{v} S) (Box S) := by
  classical
  let : TopologicalSpace (ProdSpace.{v} S) := Box S
  rintro ⟨σ, hlegal, hwin⟩
  let M := @BMMove (ProdSpace.{v} S) (Box S)
  choose pick hp using (fun (A : M) (b : L) => boxReply hS A b)
  let step (n : ℕ) (h : Fin n → M × M) (b : L) : M × M :=
    let A := σ n (fun i => (h i).1) (fun i => (h i).2)
    (A, ⟨⟨cyl (pick A b), cylOpen _⟩, (hp A b).1⟩)
  let F (n : ℕ) (q : Fin (n+1) → L) (j : J) (k : ℕ) : L :=
    let c (m : ℕ) := if hm : m < n+1 then q ⟨m, hm⟩ else ⊥
    (pick (play step c n).1 (c n) j).2 k
  let E (a : L) : Set L := ⋃ n : ℕ, range (fun p : (Fin (n+1) → Iic a) × J × ℕ => F n (fun i => (p.1 i).val) p.2.1 p.2.2)
  have hE (a : L) : (E a).Countable := by
    let : Countable (Iic a) := (smallClosed small a).to_subtype
    exact countable_iUnion fun n => countable_range _
  have hm : Monotone E := by
    intro a b hab x hx
    rcases mem_iUnion.1 hx with ⟨n, ⟨⟨q, j, k⟩, rfl⟩⟩
    exact mem_iUnion.2 ⟨n, ⟨⟨fun i => ⟨(q i).val, (q i).property.trans hab⟩, j, k⟩, rfl⟩⟩
  obtain ⟨d, hdS, hd⟩ := hs (clubClosure ⊥ big E hm hE)
  let : Countable (Iio d) := (small d).to_subtype
  let : Nonempty (Iio d) := ⟨⟨⊥, hd.1⟩⟩
  obtain ⟨seq, hseq⟩ := exists_surjective_nat (Iio d)
  let b (n : ℕ) := (seq n).val
  let A (n : ℕ) := (play step b n).1
  let B (n : ℕ) := (play step b n).2
  let P (n : ℕ) := pick (A n) (b n)
  have hB (n : ℕ) : carried (B n) = cyl (S := S) (P n) := rfl
  have hBA (n : ℕ) : carried (B n) ⊆ carried (A n) := (hp _ _).2.1
  have follows (n : ℕ) : A n = σ n (fun i => A i.val) (fun i => B i.val) := by
    change σ n (fun i => (hist step b n i).1) (fun i => (hist step b n i).2) = _
    simp only [histPlay, A, B]
  have hAB (n : ℕ) : carried (A (n+1)) ⊆ carried (B n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [follows]
      apply hlegal
      refine ⟨fun i => hBA i, fun i j hij => ?_⟩
      change carried (A j.val) ⊆ carried (B i.val)
      rw [hij]
      exact ih i.val (by have := j.isLt; omega)
  have monoB : Antitone fun n => carried (B n) :=
    antitone_nat_of_succ_le fun n => (hBA (n+1)).trans (hAB n)
  have hP (n : ℕ) (j : J) (k : ℕ) : (P n j).2 k < d := by
    let a := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1) => b i)
    have ha : a < d := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ => (seq i).property
    apply hd.2 a ha
    let q (i : Fin (n+1)) : Iic a := ⟨b i, show b i ≤ a from
      Finset.le_sup' (fun i : Fin (n+1) => b i) (Finset.mem_univ i)⟩
    refine mem_iUnion.2 ⟨n, ⟨(q,j,k), ?_⟩⟩
    let c (m : ℕ) := if hm : m < n+1 then b m else ⊥
    change (pick (play step c n).1 (c n) j).2 k = _
    have hc (m : ℕ) (hm : m < n+1) : c m = b m := dif_pos hm
    have hh := histCongr step c b n (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    simp only [P, A, play, hh, hc n (Nat.lt_succ_self n)]
  have compat (m n : ℕ) (j : J) (k : ℕ) (hm : k < (P m j).1) (hn : k < (P n j).1) :
      (P m j).2 k = (P n j).2 k := by
    obtain ⟨x, hx⟩ := (B (max m n)).2
    have hxm : x ∈ carried (B m) := monoB (le_max_left m n) hx
    have hxn : x ∈ carried (B n) := monoB (le_max_right m n) hx
    rw [hB] at hxm hxn
    exact (hxm j k hm).symm.trans (hxn j k hn)
  let g (j : J) (k : ℕ) := if h : ∃ n, k < (P n j).1 then (P h.choose j).2 k else ⊥
  have hg (n : ℕ) (j : J) (k : ℕ) (hk : k < (P n j).1) : g j k = (P n j).2 k := by
    have h : ∃ n, k < (P n j).1 := ⟨n, hk⟩
    exact (dif_pos h).trans (compat _ _ _ _ h.choose_spec hk)
  have hlub (j : J) : IsLUB (range (g j)) d := by
    constructor
    · rintro _ ⟨k, rfl⟩
      unfold g
      split
      · exact (hP _ _ _).le
      · exact bot_le
    · intro a ha
      apply le_of_not_gt
      intro had
      obtain ⟨n, hn⟩ := hseq ⟨a, had⟩
      obtain ⟨k, hk, hbk⟩ := (hp (A n) (b n)).2.2 j
      have hle : g j k ≤ a := ha (mem_range_self k)
      rw [hg n j k hk] at hle
      have heq : b n = a := congrArg Subtype.val hn
      have hh : (P n j).2 k ≤ b n := hle.trans (le_of_eq heq.symm)
      exact hbk.not_ge hh
  let x : ProdSpace.{v} S := fun j => ⟨⟨g j, d, hdS j, hlub j⟩⟩
  refine hwin A B (fun n => ⟨hBA n, hAB n⟩) follows ⟨x, mem_iInter.2 fun n => ?_⟩
  change x ∈ carried (B n)
  rw [hB]
  exact fun j k hk => hg n j k hk
end

lemma winDense {Y : Type*} [t : TopologicalSpace Y] [Nonempty Y] (D : ℕ → Set Y)
    (ho : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n)) (he : ¬ (⋂ n, D n).Nonempty) :
    BMPlayerIHasWinningStrategy t := by
  let σ (n : ℕ) : (Fin n → BMMove t) → (Fin n → BMMove t) → BMMove t :=
    match n with
    | 0 => fun _ _ => ⟨⟨univ, isOpen_univ⟩, univ_nonempty⟩
    | k+1 => fun _ B => ⟨⟨(B (Fin.last k)).1.carrier ∩ D k, (B (Fin.last k)).1.isOpen.inter (ho k)⟩,
        (hd k).inter_open_nonempty _ (B (Fin.last k)).1.isOpen (B (Fin.last k)).2⟩
  refine ⟨σ, fun n A B h => inter_subset_left, fun A B h hf hne => he ?_⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, mem_iInter.2 fun n => ?_⟩
  have hx' := (h (n+1)).1 (mem_iInter.1 hx (n+1))
  rw [hf (n+1)] at hx'
  exact hx'.2

section
variable {L : Type} {I : Type w} [LinearOrder L] [OrderBot L] [NoMaxOrder L]

-- The tests synchronize coordinate suprema with the distinguished coordinate.
set_option maxHeartbeats 1500000 in
lemma prodWin (e : L ≃ I) (r : L → L) (hr : ∀ a, r a = ⊥ ∨ r a < a)
    (small : ∀ a : L, (Iic a).Countable)
    (hS : ∀ b, IsCofinal {a | b < r a}) :
    BMPlayerIHasWinningStrategy (Y := ProdSpace.{v} (fun i => {a | e.symm i < r a})) Pi.topologicalSpace := by
  classical
  let S (i : I) : Set L := {a | e.symm i < r a}
  have hcof (i : I) : IsCofinal (S i) := hS _
  have hEnum (a : L) : ∃ f : ℕ → Iic a, Function.Surjective f := by
    let : Countable (Iic a) := (small a).to_subtype
    let : Nonempty (Iic a) := ⟨⟨a, le_rfl⟩⟩
    exact exists_surjective_nat _
  choose en hen using hEnum
  let i₀ := e ⊥
  let coordinate (m : ℕ) (a : L) : I := e (en a m).val
  let G : Bool × ℕ × ℕ × ℕ → Set (ProdSpace.{v} S) := fun (b,n,m,k) =>
    if b then test i₀ (coordinate m) (fun _ => i₀) n k
    else test i₀ (fun _ => i₀) (coordinate m) n k
  have ho (q) : IsOpen (G q) := by
    obtain ⟨b,n,m,k⟩ := q
    cases b
    · exact testOpen (S' := S) i₀ (fun _ => i₀) (coordinate m) n k
    · exact testOpen (S' := S) i₀ (coordinate m) (fun _ => i₀) n k
  have hd (q) : Dense (G q) := by
    obtain ⟨b,n,m,k⟩ := q
    cases b
    · exact testDense hcof i₀ (fun _ => i₀) (coordinate m) n k
    · exact testDense hcof i₀ (coordinate m) (fun _ => i₀) n k
  obtain ⟨f, hf⟩ := exists_surjective_nat (Bool × ℕ × ℕ × ℕ)
  let : Nonempty (ProdSpace.{v} S) := ⟨fun i => (extTail (hcof i) 0 (fun _ => ⊥) ⊥).choose⟩
  apply winDense (G ∘ f) (fun n => ho _) (fun n => hd _)
  rintro ⟨x, hx⟩
  have hall (q) : x ∈ G q := by
    obtain ⟨n, rfl⟩ := hf q
    exact mem_iInter.1 hx n
  obtain ⟨d, hdS, hlub⟩ := (x i₀).down.property
  have hdS' : ⊥ < r d := by simpa [S, i₀] using hdS
  have hrlt := (hr d).resolve_left hdS'.ne'
  have hex : ∃ n, r d < eval x i₀ n := by
    by_contra! h
    exact hrlt.not_ge (hlub.2 (by rintro _ ⟨k,rfl⟩; exact h k))
  obtain ⟨n, hn⟩ := hex
  obtain ⟨m, hm⟩ := hen (eval x i₀ n) ⟨r d, hn.le⟩
  let j := e (r d)
  have hc : coordinate m (eval x i₀ n) = j := congrArg (fun a : Iic (eval x i₀ n) => e a.val) hm
  obtain ⟨a, haS, ha⟩ := (x j).down.property
  have h1 : a ≤ d := by
    apply ha.2
    rintro _ ⟨k,rfl⟩
    have h : x ∈ test i₀ (coordinate m) (fun _ => i₀) n k := hall (true,n,m,k)
    obtain ⟨l, hl⟩ := h
    rw [hc] at hl
    exact hl.le.trans (hlub.1 (mem_range_self l))
  have h2 : d ≤ a := by
    apply hlub.2
    rintro _ ⟨k,rfl⟩
    have h : x ∈ test i₀ (fun _ => i₀) (coordinate m) n k := hall (false,n,m,k)
    obtain ⟨l, hl⟩ := h
    rw [hc] at hl
    exact hl.le.trans (ha.1 (mem_range_self l))
  have eq : a = d := le_antisymm h1 h2
  have hbad : r d < r a := by simpa [S, j] using haS
  exact (eq ▸ hbad).false
end

abbrev W := (Ordinal.omega 1 : Ordinal.{0}).ToType

lemma wBig : Cardinal.aleph0 < Order.cof W := by
  rw [show Order.cof W = Ordinal.cof (Ordinal.omega 1) from Ordinal.cof_toType _, Cardinal.cof_omega_one, ← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.2 (by simp)

lemma wCount (a : W) : (Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Ordinal.card_type (r := (· < ·))]
  change (Ordinal.typein (α := W) (· < ·) a).card ≤ ℵ₀
  rw [← Order.lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph]
  exact Ordinal.typein_lt_self a

instance wNonempty : Nonempty W := Ordinal.nonempty_toType_iff.2 Ordinal.omega0_lt_omega_one.ne_zero
noncomputable instance : OrderBot W := WellFoundedLT.toOrderBot W
instance : NoMaxOrder W := (noTopOrder_iff_noMaxOrder W).1 (Order.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans wBig))

end BMCounter

open BMCounter

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342182.main) := by
  intro h
  obtain ⟨r, hr, hrs⟩ := rankExists wBig wCount
  have hc (b : W) : IsCofinal {a | b < r a} := by
    intro a
    obtain ⟨d, hd, had⟩ := hrs b (tailClub a)
    exact ⟨d, hd, had.le⟩
  let X (i : ULift W) := Fiber {a | i.down < r a}
  refine (h X (fun i => fiberTopo {a | i.down < r a}) ?_) (prodWin Equiv.ulift.symm r hr (smallClosed wCount) hc)
  intro J hJ
  let : Countable J := hJ.to_subtype
  let S (j : J) : Set W := {a | j.val.down < r a}
  obtain ⟨b, hb⟩ := limitCount wBig (countable_range fun j : J => j.val.down)
  exact boxLose S wBig wCount (fun j => hc _) ((hrs b).mono (fun a ha j => (hb ⟨j, rfl⟩).trans_lt ha))
