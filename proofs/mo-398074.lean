import OMAStatements.S_mo_398074

/-!
# Laver generic reals and ground-model involutions
Source: https://mathoverflow.net/questions/398074/relation-between-laver-generic-reals
Credit: @Cameron-Lyons

Answer. Fix a countable transitive model M. For two Laver generic
reals x,y over M, exactly the following condition characterizes
M[x] = M[y]. There is a permutation p of the naturals in M,
with p its own inverse, such that p sends the range of x to
the range of y modulo finite difference. The relation is Fσ on
infinite subsets of the naturals, since M is countable and,
for fixed p and starting point, the coordinate tests are closed.
On generic subranges of a common Laver real this reduces to
finite difference. Furthermore any Laver tree of generics has
a subtree with the same stem on which the extension determines
the entire branch.

Here is the passage from forcing semantics to the combinatorial
statement below. Interpret the three collections in Ground as
the functions, sets and tables belonging to M. They have the
listed closure properties by separation and replacement in M.
All relevant operations on natural numbers and tables are
absolute. A generic real is eventually strictly increasing, by
thinning every successor set above a stem. Thus it and its
range X recover each other over M. The finite stem is harmless,
since any particular finite string of integers belongs to M.

Every such X passes. In M start with any Laver condition, and
thin it so that all entries past the stem increase strictly
above the maximum of the stem (or above zero). Each node above
the stem can now be indexed unambiguously by the finite set
of entries through it, including the fixed stem. Give any
unused indices arbitrary infinite successor sets. Thin this
table by the appropriate density lemma, and keep just the
allowed successors at all nodes. This gives a pure extension
on which the generic range follows that ground table. The
density proofs below work inside M and the test properties
are absolute. This argument applies to every parameter in M.

For generic X, coded G X Y is equivalent to Y belonging to M[X].
One implication reconstructs all bits past a fixed integer
by taking any sufficiently large point of X and reading the
table on the prefix through that point. The other uses the
following standard pure decision argument. For any finite
question, call a node good if its cone can be thinned without
changing its stem to decide the question. Infinitely many good
immediate successors imply goodness, by retaining an infinite
set with the same answer and taking the union of the witnessing
trees. A bad node would therefore give a Laver tree of bad
nodes. Any deciding extension would have a good stem there,
contradicting ordinary decision density.

Now fix a name for Y and any condition forcing it to be a set
of integers. Arrange increasing tails as before. At each node
take for each successor m a pure extension of that cone deciding
all bits of the name through m. Recurse in the resulting trees,
never changing previously fixed successor sets. The fusion is
a Laver condition and the decisions form one ground table r on
finite prefixes. The increasing tail above the fixed stem makes
the table unambiguous. Genericity gives such a condition in the
filter, hence a code in the exact sense of the statement. This
explains the external use of forcing. Mutual membership of the
generic reals is equivalent to equality of the extensions.

The genericity qualification matters for the comparison with
Mathias forcing. In M one can thin a Laver tree so that distinct
nodes have disjoint sets of successors. List all nodes infinitely
often and give each a fresh successor each time. Thus for a generic
Z, each sufficiently late value of Z encodes the whole preceding
prefix via a table in M. Even and odd subsequences of Z separately
recover Z and have infinite symmetric difference. So the literal
version for arbitrary infinite subranges fails. In fact if X is
itself Laver generic and contained in Z then Z is coded from X.
The proximity lemma below puts every late point of Z close to a
point of X, which by rapidity of Z forces equality. Hence every
such X is cofinite in Z.

Lean proves the two density lemmas, the reading and matching
arguments and the subtree assertion below. In the final step
apply the latter to sequences past the original stem. Deleting
or restoring the finitely many stem values does not affect
agreement modulo finite sets under a permutation. The subtree
may be chosen in the surrounding universe, as in the question.
-/

namespace OMA.S_mo_398074

open Set Function
open scoped Classical

noncomputable section

/-! ## Predictions across a gap -/

def reads (G : Ground) (X Y : RealSet) :=
  ∃ h ∈ G.maps, ∃ r ∈ G.rules, ∃ N : ℕ,
    ∀ u ∈ X, N ≤ u → ∀ t ≥ u, (∀ v ∈ X, u < v → h t < v) →
      ∀ i, N ≤ i → i ≤ t → (i ∈ Y ↔ i ∈ r (clip X u))

def supported (G : Ground) (X : RealSet) :=
  X.Infinite ∧ ∀ g ∈ G.maps, ∃ S ∈ G.sets, sparse g S ∧ ∃ N : ℕ, ∀ x ∈ X, N ≤ x → x ∈ S

def mutualGap (G : Ground) (X Y : RealSet) := reads G X Y ∧ reads G Y X

/-! ## Finite bounds and rapid growth -/

@[simp] lemma mem_clip {X : RealSet} {u i : ℕ} : i ∈ clip X u ↔ i ≤ u ∧ i ∈ X := by
  simp [clip, Nat.lt_succ_iff]

lemma predicted {r : Predictor} {X : RealSet} {u t y : ℕ} (hu : u ≤ t)
    (hy : y ∈ r (clip X u)) (ht : t < y) :
    ∃ a ∈ r (clip X u), t < a ∧ a ≤ cost r t := by
  have hs : clip X u ∈ (Finset.range (t+1)).powerset := by
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_clip.mp hi).1.trans hu))
  have h : ∃ n ∈ r (clip X u), t < n := ⟨y, hy, ht⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  have hh : firstAfter (r (clip X u)) t ≤ cost r t :=
    Finset.le_sup (f := fun s => firstAfter (r s) t) hs
  simpa [firstAfter, h] using hh

def rapid (G : Ground) (X : RealSet) :=
  ∀ g ∈ G.maps, (∀ a, a ≤ g a) →
    ∃ N : ℕ, ∀ a ∈ X, N ≤ a → ∀ b ∈ X, a < b → g a < b

lemma supported.rapid {G : Ground} {X : RealSet} (hx : supported G X) :
    OMA.S_mo_398074.rapid G X := by
  intro g hg hge
  obtain ⟨S, _, hs, N, hn⟩ := hx.2 g hg
  refine ⟨N, fun a ha hna b hb hab => ?_⟩
  exact (hge (g a)).trans_lt (hs a (hn a ha hna) b (hn b hb (hna.trans hab.le)) hab)

lemma supported.sub {G : Ground} {Z X : RealSet} (hz : supported G Z)
    (hi : X.Infinite) (h : X ⊆ Z) : supported G X := by
  refine ⟨hi, fun g hg => ?_⟩
  obtain ⟨S, hS, hs, N, hn⟩ := hz.2 g hg
  exact ⟨S, hS, hs, N, fun a ha => hn a (h ha)⟩

/-! ## A pure thinning with sparse union -/

lemma dense_spacing (g : ℕ → ℕ) : dense (spacing g) := by
  intro P hp
  obtain ⟨u, hu⟩ := exists_surjective_nat (Finset ℕ)
  let L := fun n : ℕ => u (Nat.unpair n).1
  choose F hF hgt using (fun n k => (hp (L n)).exists_gt k)
  let B (x : ℕ) := (Finset.range (x+1)).sup fun i => g (g i)
  let a : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (F 0 0)
    (fun n x => F (n+1) (max x (B x)))
  have hmem : ∀ i, a i ∈ P (L i) := by
    rintro (_ | n)
    · exact hF 0 0
    · exact hF (n+1) (max (a n) (B (a n)))
  have hstep (n : ℕ) : max (a n) (B (a n)) < a (n+1) := hgt (n+1) _
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    (le_max_left _ _).trans_lt (hstep n)
  let U : Predictor := fun s => {x | ∃ i, L i = s ∧ a i = x}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨k, hk⟩ := hu s
    apply Set.infinite_of_injective_forall_mem (f := fun n => a (Nat.pair k n))
    · intro i j h
      have hp' := congrArg Nat.unpair (ha.injective h)
      simpa using hp'
    · exact fun n => ⟨Nat.pair k n, by simp [L, hk], rfl⟩
  · rintro s x ⟨i, rfl, rfl⟩
    exact hmem i
  · rintro x ⟨s, i, _, rfl⟩ y ⟨t, j, _, rfl⟩ h
    have hstep' : g (g (a i)) ≤ B (a i) :=
      Finset.le_sup (f := fun k => g (g k)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hij : i + 1 ≤ j := ha.lt_iff_lt.mp h
    exact (hstep'.trans (le_max_right _ _)).trans_lt ((hstep i).trans_le (ha.monotone hij))

/-! ## Diagonal convergence along every row -/

lemma same_bit (A : {S : RealSet // S.Infinite}) (p : ℕ → Prop) :
    ∃ B : {S : RealSet // S.Infinite}, B.val ⊆ A.val ∧
      ∀ u ∈ B.val, ∀ v ∈ B.val, (p u ↔ p v) := by
  have hu : A.val = {x | x ∈ A.val ∧ p x} ∪ {x | x ∈ A.val ∧ ¬p x} := by
    ext x
    simp only [mem_union, mem_ofPred_eq]
    tauto
  rcases Set.infinite_union.mp (hu ▸ A.property) with h | h
  · exact ⟨⟨_, h⟩, fun _ h' => h'.1, fun _ h₁ _ h₂ => iff_of_true h₁.2 h₂.2⟩
  · exact ⟨⟨_, h⟩, fun _ h' => h'.1, fun _ h₁ _ h₂ => iff_of_false h₁.2 h₂.2⟩

lemma diagonal (A : RealSet) (hA : A.Infinite) (R : ℕ → RealSet) :
    ∃ B : RealSet, B.Infinite ∧ B ⊆ A ∧ ∀ t, ∃ k : ℕ,
      ∀ u ∈ B, k < u → ∀ v ∈ B, k < v → ∀ i ≤ t, (i ∈ R u ↔ i ∈ R v) := by
  choose F hsub heq using (fun n S => same_bit S (fun u => n ∈ R u))
  let W : ℕ → {S : RealSet // S.Infinite} := Nat.rec (motive := fun _ => {S : RealSet // S.Infinite})
    ⟨A, hA⟩ (fun n S => F n S)
  have hw : Antitone (fun n => (W n).val) := antitone_nat_of_succ_le (fun n => hsub n (W n))
  choose pick hp hgt using (fun n k => (W n).property.exists_gt k)
  let a : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0 0) (fun n z => pick (n+1) z)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => hgt (n+1) (a n)
  have hmem : ∀ i, a i ∈ (W i).val := by
    rintro (_ | n)
    · exact hp 0 0
    · exact hp (n+1) (a n)
  have hlate {n i t : ℕ} (h : a t < a n) (hit : i ≤ t) :
      a n ∈ (F i (W i)).val := by
    have hle : i + 1 ≤ n := hit.trans_lt (ha.lt_iff_lt.mp h)
    exact hw hle (hmem n)
  refine ⟨range a, Set.infinite_range_of_injective ha.injective, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hw (Nat.zero_le i) (hmem i)
  · intro t
    refine ⟨a t, ?_⟩
    rintro _ ⟨n, rfl⟩ hn _ ⟨m, rfl⟩ hm i hit
    exact heq i (W i) _ (hlate hn hit) _ (hlate hm hit)

lemma dense_converges (r : Predictor) : dense (converges r) := by
  intro P hp
  choose U hi hsub hdiag using (fun s => diagonal (P s) (hp s) (fun m => r (insert m s)))
  refine ⟨U, hi, hsub, fun s t => ?_⟩
  obtain ⟨k, hk⟩ := hdiag s t
  refine ⟨k, fun m hm hkm i hit => ⟨fun hmem => ?_, ?_⟩⟩
  · exact ⟨k, fun v hv hkv => (hk m hm hkm v hv hkv i hit).mp hmem⟩
  · rintro ⟨l, hl⟩
    obtain ⟨v, hv, hbig⟩ := (hi s).exists_gt (max k l)
    obtain ⟨hkv, hlv⟩ := max_lt_iff.mp hbig
    exact (hk m hm hkm v hv hkv i hit).mpr (hl v hv hlv)

/-! ## How a dense test supplies a prediction -/

section

variable {G : Ground} {X Y : RealSet}

lemma follows.pool_tail {U : Predictor} (h : follows X U) (hx : X.Infinite) :
    ∃ N : ℕ, ∀ x ∈ X, N ≤ x → x ∈ pool U := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨y, hy, hky⟩ := hx.exists_gt k
  refine ⟨y+1, fun x hxX hyx => ?_⟩
  have hy' : y ∈ clip X (x-1) := mem_clip.mpr ⟨by omega, hy⟩
  let u := (clip X (x-1)).max' ⟨y, hy'⟩
  have hu : u ∈ clip X (x-1) := Finset.max'_mem _ _
  obtain ⟨hux, huX⟩ := mem_clip.mp hu
  have hyu : y ≤ u := Finset.le_max' _ y hy'
  refine ⟨clip X u, hk u huX (hky.le.trans hyu) x hxX (by omega) ?_⟩
  intro v hv huv
  by_contra! hlt
  have hv' : v ∈ clip X (x-1) := mem_clip.mpr ⟨by omega, hv⟩
  exact huv.not_ge (Finset.le_max' _ v hv')

lemma passes.support {X : RealSet} (h : passes G X) : supported G X := by
  refine ⟨h.1, fun g hg => ?_⟩
  obtain ⟨U, hU, _, hd, hf⟩ := h.2.1 g hg (dense_spacing g)
  exact ⟨_, G.unionRows U hU, hd, hf.pool_tail h.1⟩

lemma clip_next {u m : ℕ} (hm : m ∈ X) (hum : u < m)
    (hmin : ∀ v ∈ X, u < v → m ≤ v) : clip X m = insert m (clip X u) := by
  ext i
  simp only [mem_clip, Finset.mem_insert]
  constructor
  · rintro ⟨hle, hi⟩
    rcases le_or_gt i u with h | h
    · exact Or.inr ⟨h, hi⟩
    · exact Or.inl (le_antisymm hle (hmin i hi h))
  · rintro (rfl | ⟨h, hi⟩)
    · exact ⟨le_rfl, hm⟩
    · exact ⟨h.trans hum.le, hi⟩

lemma passes.read (hx : passes G X) (h : coded G X Y) : reads G X Y := by
  obtain ⟨r, hr, n, hcode⟩ := h
  obtain ⟨U, hU, _, hc, k, hk⟩ := hx.2.2 r hr (dense_converges r)
  refine ⟨_, G.delays r hr U hU, _, G.limits r hr U hU, max n k, ?_⟩
  intro u hu hlarge t hut hgap i hi hit
  have ex := hx.1.exists_gt u
  let m := Nat.find ex
  obtain ⟨hm, hum⟩ := Nat.find_spec ex
  have hmin : ∀ v ∈ X, u < v → m ≤ v := fun v hv huv => Nat.find_min' ex ⟨hv, huv⟩
  have hmU := hk u hu (le_of_max_le_right hlarge) m hm hum hmin
  have hdm := hgap m hm hum
  have htm : t < m := (le_max_left _ _).trans_lt hdm
  have hs : clip X u ∈ (Finset.range (t+1)).powerset := by
    apply Finset.mem_powerset.mpr
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_clip.mp ha).1.trans hut))
  have hcut : cutoff r U (clip X u) t < m :=
    (Finset.le_sup (f := fun s => cutoff r U s t) hs).trans_lt ((le_max_right _ _).trans_lt hdm)
  rw [cutoff, dif_pos (hc _ _)] at hcut
  have hnm := (le_of_max_le_left hlarge).trans hum.le
  rw [hcode m hm hnm i (le_of_max_le_left hi) (hit.trans htm.le), clip_next hm hum hmin]
  exact Nat.find_spec (hc _ _) m hmU hcut i hit

end

/-! ## Equivalence of the two kinds of reading -/

section

variable {G : Ground} {X Y : RealSet}

lemma read_iff (hx : passes G X) : coded G X Y ↔ reads G X Y := by
  refine ⟨hx.read, ?_⟩
  rintro ⟨h, hh, r, hr, n, hread⟩
  obtain ⟨g, hg, _, gb⟩ := G.bound h hh h hh
  obtain ⟨k, hk⟩ := hx.support.rapid g hg (fun a => (gb a).1)
  refine ⟨r, hr, max n k, fun m hm hbig i hi him => ?_⟩
  have gap : ∀ v ∈ X, m < v → h m < v := fun v hv hmv =>
    (gb m).2.1.trans_lt (hk m hm (le_of_max_le_right hbig) v hv hmv)
  exact hread m hm (le_of_max_le_left hbig) m le_rfl gap i (le_of_max_le_left hi) him

lemma change_reading (hx : passes G X) (hy : passes G Y) :
    sameExtension G X Y ↔ mutualGap G X Y :=
  and_congr (read_iff hx) (read_iff hy)

end

/-! ## Every late point is close to a point of the input -/

def nearTail (g : ℕ → ℕ) (X Y : RealSet) :=
  ∃ L : ℕ, ∀ y ∈ Y, L ≤ y → ∃ x ∈ X, close g x y

lemma proximity {G : Ground} {X Y : RealSet} (hrd : reads G X Y)
    (hx : X.Infinite) (hy : supported G Y) : ∃ g ∈ G.maps, nearTail g X Y := by
  obtain ⟨h, hh, r, hr, N, hread⟩ := hrd
  obtain ⟨g, hg, gm, gb⟩ := G.bound h hh _ (G.prices r hr)
  obtain ⟨n, hfast⟩ := hy.rapid g hg (fun a => (gb a).1)
  obtain ⟨x₀, hx₀, hx₀gt⟩ := hx.exists_gt (max n N)
  refine ⟨g, hg, x₀, fun y hyY hxy => ?_⟩
  have h0 : x₀ ∈ clip X y := mem_clip.mpr ⟨hxy, hx₀⟩
  let u := (clip X y).max' ⟨x₀, h0⟩
  obtain ⟨huy, hu⟩ := mem_clip.mp ((clip X y).max'_mem ⟨x₀, h0⟩)
  have hxu : x₀ ≤ u := Finset.le_max' (clip X y) x₀ h0
  have hnu : n ≤ u := (lt_of_le_of_lt (le_max_left _ _) hx₀gt).le.trans hxu
  have hNu : N ≤ u := (lt_of_le_of_lt (le_max_right _ _) hx₀gt).le.trans hxu
  by_cases hv : ∃ v ∈ X, u < v ∧ v ≤ g y
  · obtain ⟨v, hvX, huv, hvg⟩ := hv
    have hyv : y < v := by
      by_contra! hle
      exact huv.not_ge (Finset.le_max' (clip X y) v (mem_clip.mpr ⟨hle, hvX⟩))
    exact ⟨v, hvX, hvg, hyv.le.trans (gb v).1⟩
  refine ⟨u, hu, huy.trans (gb y).1, ?_⟩
  by_contra! hgy
  have hgap : ∀ v ∈ X, u < v → h y < v := by
    intro v hvX huv
    exact (gb y).2.1.trans_lt (lt_of_not_ge (fun hle => hv ⟨v, hvX, huv, hle⟩))
  have agree := hread u hu hNu y huy hgap
  have hpred := (agree y (hNu.trans huy) le_rfl).mp hyY
  obtain ⟨a, ha, hua, hag⟩ := predicted le_rfl hpred ((gb u).1.trans_lt hgy)
  have ha₁ := hag.trans (gb u).2.2
  have ha₂ := ha₁.trans_lt hgy
  have haY := (agree a (hNu.trans hua.le) ha₂.le).mpr ha
  have hfa := hfast a haY (hnu.trans hua.le)
  obtain ⟨b, hb, hab, hbg⟩ := predicted hua.le hpred ha₂
  have hb₁ := hbg.trans (gb a).2.2
  have hb₂ := hb₁.trans_lt (hfa y hyY ha₂)
  have hbY := (agree b (hNu.trans (hua.trans hab).le) hb₂.le).mpr hb
  exact (hfa b hbY hab).not_ge hb₁

/-! ## Sparse sets give a matching -/

section

lemma nearTail.mono {f g : ℕ → ℕ} {X Y : RealSet} (h : nearTail f X Y)
    (hfg : ∀ i, f i ≤ g i) : nearTail g X Y := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun y hy hny => ?_⟩
  obtain ⟨x, hx, hxy, hyx⟩ := hn y hy hny
  exact ⟨x, hx, hxy.trans (hfg y), hyx.trans (hfg x)⟩

lemma joint {G : Ground} {X Y : RealSet} (hx : supported G X) (hy : supported G Y)
    (h : mutualGap G X Y) :
    ∃ g ∈ G.maps, Monotone g ∧ (∀ a, a ≤ g a) ∧ nearTail g X Y ∧ nearTail g Y X := by
  obtain ⟨f, hf, h₁⟩ := proximity h.1 hx.1 hy
  obtain ⟨k, hk, h₂⟩ := proximity h.2 hy.1 hx
  obtain ⟨g, hg, gm, gb⟩ := G.bound f hf k hk
  exact ⟨g, hg, gm, fun a => (gb a).1, h₁.mono (fun a => (gb a).2.1),
    h₂.mono (fun a => (gb a).2.2)⟩

variable {g : ℕ → ℕ} {S T : RealSet} {a b c : ℕ}

lemma pair.symm (h : pair g S T a b) : pair g S T b a := by
  refine ⟨⟨h.1.2, h.1.1⟩, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

lemma sparse.unique (hs : sparse g S) (gm : Monotone g)
    (hb : b ∈ S) (hc : c ∈ S) (hab : close g a b) (hac : close g a c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact False.elim ((hs b hb c hc h).not_ge (hac.2.trans (gm hab.1)))
  · exact h
  · exact False.elim ((hs c hc b hb h).not_ge (hab.2.trans (gm hac.1)))

lemma pair.unique (hs : sparse g S) (ht : sparse g T) (gm : Monotone g)
    (ge : ∀ n, n ≤ g n) (hab : pair g S T a b) (hac : pair g S T a c) : b = c := by
  have haa : close g a a := ⟨ge a, ge a⟩
  rcases hab.2 with ⟨as', bt⟩ | ⟨at', bs⟩ <;> rcases hac.2 with ⟨as₁, ct⟩ | ⟨at₁, cs⟩
  · exact ht.unique gm bt ct hab.1 hac.1
  · exact (ht.unique gm bt at₁ hab.1 haa).trans (hs.unique gm as' cs haa hac.1)
  · exact (hs.unique gm bs as₁ hab.1 haa).trans (ht.unique gm at' ct haa hac.1)
  · exact hs.unique gm bs cs hab.1 hac.1

lemma exchange_eq (hs : sparse g S) (ht : sparse g T) (gm : Monotone g)
    (ge : ∀ n, n ≤ g n) (h : pair g S T a b) : exchange g S T a = b := by
  have hex : ∃ k, pair g S T a k := ⟨b, h⟩
  rw [exchange, dif_pos hex]
  exact pair.unique hs ht gm ge (Nat.find_spec hex) h

lemma exchange_le (S T : RealSet) (ge : ∀ n, n ≤ g n) (a : ℕ) :
    exchange g S T a ≤ g a := by
  unfold exchange
  split
  · rename_i h
    exact (Nat.find_spec h).1.2
  · exact ge a

lemma exchange_twice (hs : sparse g S) (ht : sparse g T) (gm : Monotone g)
    (ge : ∀ n, n ≤ g n) : Involutive (exchange g S T) := by
  intro a
  by_cases ha : ∃ b, pair g S T a b
  · obtain ⟨b, hb⟩ := ha
    rw [exchange_eq hs ht gm ge hb, exchange_eq hs ht gm ge hb.symm]
  · have hfix : exchange g S T a = a := dif_neg ha
    rw [hfix, hfix]

end

/-! ## A ground-model involution -/

section

variable {G : Ground} {p g : ℕ → ℕ} {X Y : RealSet}

lemma big_image (hi : Involutive p) (gm : Monotone g) (hp : ∀ n, p n ≤ g n)
    {N y : ℕ} (hy : g N < y) : N < p y := by
  by_contra! h
  exact hy.not_ge (by simpa [hi y] using (hp (p y)).trans (gm h))

lemma two_tails (hi : Involutive p) (gm : Monotone g) (hp : ∀ n, p n ≤ g n)
    (h₁ : ∃ N : ℕ, ∀ y ∈ Y, N ≤ y → p y ∈ X)
    (h₂ : ∃ N : ℕ, ∀ x ∈ X, N ≤ x → p x ∈ Y) :
    ∃ N : ℕ, ∀ y ≥ N, (y ∈ Y ↔ p y ∈ X) := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  refine ⟨max m (g n + 1), fun y hy => ⟨fun h => hm y h (le_of_max_le_left hy), fun h => ?_⟩⟩
  have hny : g n < y := le_of_max_le_right hy
  simpa only [hi y] using hn (p y) h (big_image hi gm hp hny).le

lemma sendTail {S T : RealSet} (gm : Monotone g)
    (he : ∀ a b, pair g S T a b → p a = b)
    (hx : ∃ N : ℕ, ∀ x ∈ X, N ≤ x → x ∈ S)
    (hy : ∃ N : ℕ, ∀ y ∈ Y, N ≤ y → y ∈ T) (hn : nearTail g X Y) :
    ∃ N : ℕ, ∀ y ∈ Y, N ≤ y → p y ∈ X := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hn
  refine ⟨max (max m n) (g k + 1), fun y hy hlarge => ?_⟩
  obtain ⟨⟨hm', hn'⟩, hk'⟩ := (and_congr_left' max_le_iff).mp (max_le_iff.mp hlarge)
  obtain ⟨x, hx, hxy⟩ := hn y hy hn'
  have hl : k < x := lt_of_not_ge (fun h => (show g k < y from hk').not_ge (hxy.2.trans (gm h)))
  have hpair : pair g S T x y := ⟨hxy, Or.inl ⟨hk x hx hl.le, hm y hy hm'⟩⟩
  rwa [he y x hpair.symm]

lemma recover (hx : supported G X) (hy : supported G Y) (h : mutualGap G X Y) :
    byInvolution G X Y := by
  obtain ⟨g, hg, gm, ge, hxy, hyx⟩ := joint hx hy h
  obtain ⟨S, hS, hs, hxs⟩ := hx.2 g hg
  obtain ⟨T, hT, ht, hyt⟩ := hy.2 g hg
  have hi := exchange_twice hs ht gm ge
  refine ⟨_, G.swap g hg S hS T hT, hi, two_tails hi gm (exchange_le S T ge) ?_ ?_⟩
  · exact sendTail gm (fun _ _ => exchange_eq hs ht gm ge) hxs hyt hxy
  · apply sendTail gm _ hyt hxs hyx
    intro a b hab
    exact exchange_eq hs ht gm ge ⟨hab.1, hab.2.symm⟩

end

/-! ## Recovering the codes and the common range case -/

section

variable {G : Ground} {X Y Z : RealSet}

lemma read_preimage {p : ℕ → ℕ} (hp : p ∈ G.maps)
    (h : ∃ N : ℕ, ∀ n ≥ N, (n ∈ Y ↔ p n ∈ X)) : reads G X Y := by
  obtain ⟨N, hn⟩ := h
  obtain ⟨g, hg, gm, gb⟩ := G.bound p hp p hp
  refine ⟨g, hg, _, G.pre p hp, N, fun u _ _ t _ hgap i hi hit => ?_⟩
  change i ∈ Y ↔ p i ∈ clip X u
  rw [hn i hi, mem_clip]
  refine ⟨fun hpX => ⟨?_, hpX⟩, And.right⟩
  exact le_of_not_gt fun hlt => (hgap (p i) hpX hlt).not_ge ((gb i).2.1.trans (gm hit))

lemma reverse_map (h : byInvolution G X Y) : mutualGap G X Y := by
  obtain ⟨p, hp, hi, N, hn⟩ := h
  refine ⟨read_preimage hp ⟨N, hn⟩, read_preimage hp ?_⟩
  obtain ⟨g, _, gm, gb⟩ := G.bound p hp p hp
  refine ⟨g N + 1, fun n hne => ?_⟩
  have hn' := (big_image hi gm (fun i => (gb i).2.1) (show g N < n from hne)).le
  simpa only [hi n] using (hn (p n) hn').symm

lemma fixes_tail (hz : rapid G Z) {p : ℕ → ℕ} (hp : p ∈ G.maps) (hi : Involutive p) :
    ∃ N : ℕ, ∀ z ∈ Z, N ≤ z → p z ∈ Z → p z = z := by
  obtain ⟨g, hg, gm, gb⟩ := G.bound p hp p hp
  obtain ⟨n, hn⟩ := hz g hg (fun i => (gb i).1)
  refine ⟨g n + 1, fun z hzZ hlarge hpZ => ?_⟩
  have hgz : g n < z := hlarge
  have h₁ := ((gb n).1.trans_lt hgz).le
  have h₂ := (big_image hi gm (fun i => (gb i).2.1) hgz).le
  rcases lt_trichotomy z (p z) with h | h | h
  · exact False.elim ((hn z hzZ h₁ _ hpZ h).not_ge (gb z).2.1)
  · exact h.symm
  · exact False.elim ((hn _ hpZ h₂ z hzZ h).not_ge (by simpa [hi z] using (gb (p z)).2.1))

lemma common (hz : supported G Z) (hxi : X.Infinite) (hyi : Y.Infinite)
    (hx : X ⊆ Z) (hy : Y ⊆ Z) : mutualGap G X Y ↔ tailEq X Y := by
  constructor
  · intro h
    obtain ⟨p, hp, hi, N, hn⟩ := recover (hz.sub hxi hx) (hz.sub hyi hy) h
    obtain ⟨L, hl⟩ := fixes_tail hz.rapid hp hi
    obtain ⟨g, _, gm, gb⟩ := G.bound p hp p hp
    refine ⟨max (max N L) (g N + 1), fun n hbig => ?_⟩
    obtain ⟨⟨hN, hL⟩, hg⟩ := (and_congr_left' max_le_iff).mp (max_le_iff.mp hbig)
    constructor
    · intro hnx
      have hpN := (big_image hi gm (fun i => (gb i).2.1) (show g N < n from hg)).le
      have hpy := (hn (p n) hpN).mpr (by rwa [hi n])
      rwa [hl _ (hx hnx) hL (hy hpy)] at hpy
    · intro hny
      have hpx := (hn n hN).mp hny
      rwa [hl _ (hy hny) hL (hx hpx)] at hpx
  · rintro ⟨N, hn⟩
    exact reverse_map ⟨id, G.idMap, fun _ => rfl, N, fun i hi => (hn i hi).symm⟩

end

/-! ## Thinning against all the maps at once -/

lemma selectValues (G : Ground) {P : ℕ → RealSet} (hP : ∀ n, (P n).Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, a i ∈ P i) ∧ rapid G (range a) := by
  obtain ⟨f, hf⟩ := Set.Countable.exists_surjective (show G.maps.Nonempty from ⟨_, G.idMap⟩) G.count
  choose F hF hgt using (fun n k => (hP n).exists_gt k)
  let B (n x : ℕ) := (Finset.range (n+1)).sup fun i => (f i).val x
  let a : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (F 0 0)
    (fun n x => F (n+1) (max x (B n x)))
  have hstep (n : ℕ) : max (a n) (B n (a n)) < a (n+1) := hgt (n+1) _
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    (le_max_left _ _).trans_lt (hstep n)
  refine ⟨a, hmono, ?_, ?_⟩
  · rintro (_ | n)
    · exact hF 0 0
    · exact hF (n+1) (max (a n) (B n (a n)))
  intro g hg _
  obtain ⟨i, hi⟩ := hf ⟨g, hg⟩
  refine ⟨a i, ?_⟩
  rintro _ ⟨n, rfl⟩ han _ ⟨m, rfl⟩ ham
  have hin := hmono.le_iff_le.mp han
  have hnm : n + 1 ≤ m := hmono.lt_iff_lt.mp ham
  have hgb : (f i).val (a n) ≤ B n (a n) :=
    Finset.le_sup (f := fun j => (f j).val (a n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
  rw [hi] at hgb
  exact (hgb.trans (le_max_right _ _)).trans_lt ((hstep n).trans_le (hmono.monotone hnm))

def separated (Q : Tree) := ∀ {s t x}, x ∈ Q s → x ∈ Q t → s = t

lemma thinTree (G : Ground) {P : Tree} (hp : laver P) :
    ∃ Q : Tree, laver Q ∧ (∀ s, Q s ⊆ P s) ∧ separated Q ∧
      ∃ Z, rapid G Z ∧ ∀ s, Q s ⊆ Z := by
  obtain ⟨u, hu⟩ := exists_surjective_nat (List ℕ)
  let L := fun n : ℕ => u (Nat.unpair n).1
  obtain ⟨a, ha, hmem, hz⟩ := selectValues G (P := fun i => P (L i)) (fun i => hp (L i))
  let Q : Tree := fun s => {x | ∃ i, L i = s ∧ a i = x}
  refine ⟨Q, ?_, ?_, ?_, range a, hz, ?_⟩
  · intro s
    obtain ⟨k, hk⟩ := hu s
    apply Set.infinite_of_injective_forall_mem (f := fun n => a (Nat.pair k n))
    · intro i j h
      have hp' := congrArg Nat.unpair (ha.injective h)
      simpa using hp'
    · exact fun n => ⟨Nat.pair k n, by simp [L, hk], rfl⟩
  · rintro s x ⟨i, rfl, rfl⟩
    exact hmem i
  · rintro s t x ⟨i, rfl, rfl⟩ ⟨j, rfl, he⟩
    exact congrArg L (ha.injective he.symm)
  · rintro s x ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-! ## Distinct branches cannot correspond -/

@[simp] lemma prefix_len (b : ℕ → ℕ) (n : ℕ) : (prefixAt b n).length = n := by
  simp [prefixAt]

lemma prefix_agree {b c : ℕ → ℕ} {m n i : ℕ} (h : prefixAt b m = prefixAt c n)
    (hi : i < n) : b i = c i := by
  have he : m = n := by simpa using congrArg List.length h
  subst m
  have h₁ : i < (prefixAt b n).length := by simpa
  have h₂ : i < (prefixAt c n).length := by simpa
  have hget : (prefixAt b n)[i] = (prefixAt c n)[i] := by simp only [h]
  simpa [prefixAt] using hget

lemma many_values {Q : Tree} (hs : separated Q) {c : ℕ → ℕ} (hc : branch Q c) :
    (range c).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  have he := hs (hc m) (show c m ∈ Q (prefixAt c n) from h.symm ▸ hc n)
  simpa using congrArg List.length he

lemma distinguish (G : Ground) {P : Tree} (hp : laver P) :
    ∃ Q : Tree, laver Q ∧ (∀ s, Q s ⊆ P s) ∧ ∀ b c, branch Q b → branch Q c →
      b ≠ c → ¬ byInvolution G (range b) (range c) := by
  obtain ⟨Q, hQ, hsub, hs, Z, hz, hall⟩ := thinTree G hp
  refine ⟨Q, hQ, hsub, ?_⟩
  rintro b c hb hc hne ⟨p, hpg, hi, K, hk⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨N, hn⟩ := fixes_tail hz hpg hi
  obtain ⟨x, ⟨n, rfl⟩, hx⟩ := (many_values hs hc).exists_gt
    (max (max K N) ((Finset.range (j+1)).sup c))
  have hh := (le_max_left _ _).trans hx.le
  have hjn : j < n := by
    by_contra! hle
    have hcn := Finset.le_sup (f := c) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact hx.not_ge (hcn.trans (le_max_right _ _))
  obtain ⟨m, hm⟩ := (hk _ (le_of_max_le_left hh)).mp ⟨n, rfl⟩
  have hpz : p (c n) ∈ Z := hm ▸ hall _ (hb m)
  have hfix := hn (c n) (hall _ (hc n)) (le_of_max_le_right hh) hpz
  rw [hfix] at hm
  have he := hs (hb m) (show b m ∈ Q (prefixAt c n) from hm.symm ▸ hc n)
  exact hj (prefix_agree he hjn)

end

end OMA.S_mo_398074

open OMA.S_mo_398074

theorem OMA.solution : type_of% @OMA.S_mo_398074.main := by
  intro G
  refine ⟨⟨dense_spacing, dense_converges⟩, ?_, ?_, fun _ hp => distinguish G hp⟩
  · intro X Y hx hy
    exact (change_reading hx hy).trans ⟨recover hx.support hy.support, reverse_map⟩
  · intro Z hz X Y hx hy hxZ hyZ
    exact (change_reading hx hy).trans (common hz.support hx.1 hy.1 hxZ hyZ)
