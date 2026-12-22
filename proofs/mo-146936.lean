import OMAStatements.S_mo_146936
import Mathlib

-- Problem: mo-146936
-- Upstream: https://mathoverflow.net/questions/146936
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_146936
namespace OMA.Aux_mo_146936
variable {K : Type} (F : BaseField K)

abbrev cr : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul F.left_distrib

lemma mz (a : K) : F.mul a F.zero = F.zero := by
  let := cr F
  exact mul_zero a
lemma zm (a : K) : F.mul F.zero a = F.zero := by rw [F.mul_comm, mz]
lemma nn (a : K) : F.neg (F.neg a) = a := by
  let := cr F
  exact neg_neg a
lemma nz : F.neg F.zero = F.zero := by
  let := cr F
  exact neg_zero
lemma sub0 (a b : K) : fSub F a b = F.zero ↔ a = b := by
  let := cr F
  exact sub_eq_zero
lemma sm (n : Nat) (f : Nat → K) :
    let := cr F
    matSum F n f = ∑ k ∈ Finset.range n, f k := by
  dsimp only
  let := cr F
  induction n with
  | zero => simp [matSum]; rfl
  | succ n ih => rw [matSum, ih, Finset.sum_range_succ]; rfl

lemma sz (n : Nat) (f : Nat → K) (h : ∀ i, i < n → f i = F.zero) :
    matSum F n f = F.zero := by
  let := cr F
  rw [sm]
  exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi)

def mm (n : Nat) (a b : Nat → Nat → K) (i j : Nat) :=
  matSum F n fun k => F.mul (a i k) (b k j)

lemma assoc (m n : Nat) (a b c : Nat → Nat → K) (i j : Nat) :
    mm F m a (mm F n b c) i j = mm F n (mm F m a b) c i j := by
  let := cr F
  unfold mm
  simp only [sm]
  change (∑ k ∈ Finset.range m, a i k * ∑ l ∈ Finset.range n, b k l * c l j) =
    ∑ l ∈ Finset.range n, (∑ k ∈ Finset.range m, a i k * b k l) * c l j
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma square (A B : TwistedCpx F) (r : Int) (f : Nat → Nat → K) (i j : Nat)
    (hi : i < B.size) (hj : j < A.size) :
    twDiffMat F A B (r+1) (twDiffMat F A B r f) i j = F.zero := by
  let := cr F
  let L := mm F B.size B.delta
  let R := fun g => mm F A.size g A.delta
  have ll : L (L f) i j = 0 := by
    unfold L
    rw [assoc]
    exact sz F _ _ fun k hk => by
      change F.mul (matSum F _ _) _ = _
      rw [B.mc_eq i k hi hk, zm]
  have rr : R (R f) i j = 0 := by
    unfold R
    rw [← assoc]
    exact sz F _ _ fun k hk => by
      unfold mm
      rw [A.mc_eq k j hk hj, mz]
  have lr : L (R f) i j = R (L f) i j := assoc F _ _ _ _ _ _ _
  have ls (a b : Nat → Nat → K) : L (fun x y => a x y - b x y) i j =
      L a i j - L b i j := by
    unfold L mm
    simp only [sm, show F.mul = (· * ·) from rfl, mul_sub, Finset.sum_sub_distrib]
  have rs (a b : Nat → Nat → K) : R (fun x y => a x y - b x y) i j =
      R a i j - R b i j := by
    unfold R mm
    simp only [sm, show F.mul = (· * ·) from rfl, sub_mul, Finset.sum_sub_distrib]
  by_cases e : r % 2 = 0
  · have d : (r+1) % 2 ≠ 0 := by omega
    simp only [twDiffMat, signTwist, e, d, if_true, if_false]
    change L (fun x y => L f x y - R f x y) i j - -R (fun x y => L f x y - R f x y) i j = 0
    rw [ls, rs, ll, rr, lr]; abel
  · have d : (r+1) % 2 = 0 := by omega
    simp only [twDiffMat, signTwist, e, d, if_true, if_false]
    change L (fun x y => L f x y - -R f x y) i j - R (fun x y => L f x y - -R f x y) i j = 0
    have ln : L (fun x y => -R f x y) i j = -L (R f) i j := by
      unfold L mm
      simp only [sm, show F.mul = (· * ·) from rfl, mul_neg, Finset.sum_neg_distrib]
    have rn : R (fun x y => -R f x y) i j = -R (R f) i j := by
      unfold R mm
      simp only [sm, show F.mul = (· * ·) from rfl, neg_mul, Finset.sum_neg_distrib]
    rw [ls, rs, ln, rn, ll, rr, lr]; abel

variable {F} (C : BoundedCpx F)
abbrev P := Lex (Int × Nat)
noncomputable def pts : Finset P :=
  (Finset.Icc C.lo C.hi).biUnion fun n =>
    (Finset.range (C.dim n)).image fun i => toLex (-n,i)

lemma mem (n : Int) (i : Nat) : toLex (-n,i) ∈ pts C ↔ i < C.dim n := by
  simp only [pts, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, neg_inj]
  constructor
  · rintro ⟨m, _, k, hk, rfl, rfl⟩
    exact hk
  · intro h
    have e : C.lo ≤ n ∧ n ≤ C.hi := by
      by_contra he
      rw [C.bounded n (by omega)] at h
      omega
    exact ⟨n,e,i,h,rfl,rfl⟩

noncomputable def pt (i : Nat) : P :=
  if h : i < (pts C).card then ((pts C).orderIsoOfFin rfl ⟨i,h⟩).val else toLex (0,0)
noncomputable def deg (i : Nat) := -(ofLex (pt C i)).1
noncomputable def ix (i : Nat) := (ofLex (pt C i)).2
noncomputable def pos (n : Int) (i : Nat) : Nat :=
  if h : i < C.dim n then
    (((pts C).orderIsoOfFin rfl).symm ⟨_,(mem C n i).mpr h⟩).val else 0

lemma valid {i : Nat} (h : i < (pts C).card) : ix C i < C.dim (deg C i) := by
  rw [← mem]
  simp only [deg, ix, neg_neg, Prod.mk.eta, toLex_ofLex, pt, dif_pos h]
  exact Subtype.property _
lemma poslt {n : Int} {i : Nat} (h : i < C.dim n) : pos C n i < (pts C).card := by
  rw [pos, dif_pos h]
  exact Fin.isLt _
lemma pp {n : Int} {i : Nat} (h : i < C.dim n) : pt C (pos C n i) = toLex (-n,i) := by
  rw [pt, dif_pos (poslt C h)]
  simp [pos,h]
lemma dp {n : Int} {i : Nat} (h : i < C.dim n) : deg C (pos C n i) = n := by
  simp [deg, pp C h]
lemma ip {n : Int} {i : Nat} (h : i < C.dim n) : ix C (pos C n i) = i := by
  simp [ix, pp C h]
lemma invp {i : Nat} (h : i < (pts C).card) : pos C (deg C i) (ix C i) = i := by
  rw [pos, dif_pos (valid C h)]
  simp only [deg, ix, neg_neg, Prod.mk.eta, toLex_ofLex, pt, dif_pos h, Subtype.coe_eta, OrderIso.symm_apply_apply]
lemma earlier {i j : Nat} (hi : i < (pts C).card) (hj : j < (pts C).card)
    (e : deg C i = deg C j + 1) : i < j := by
  have lt : pt C i < pt C j := by
    unfold deg at e
    have u : (ofLex (pt C i)).1 < (ofLex (pt C j)).1 := by omega
    exact Prod.Lex.left _ _ u
  rw [pt, dif_pos hi, pt, dif_pos hj] at lt
  exact ((pts C).orderIsoOfFin rfl).lt_iff_lt.mp
    (show (pts C).orderIsoOfFin rfl ⟨i,hi⟩ < (pts C).orderIsoOfFin rfl ⟨j,hj⟩ from lt)

lemma blockSum (n : Int) (f : Nat → K)
    (hf : ∀ i, i < (pts C).card → deg C i ≠ n → f i = F.zero) :
    matSum F (pts C).card f = matSum F (C.dim n) (fun k => f (pos C n k)) := by
  let := cr F
  rw [sm, sm]
  symm
  rw [← Finset.sum_image (f := f) (g := pos C n)]
  · apply Finset.sum_subset
    · intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (poslt C (Finset.mem_range.mp hk))
    · intro i hi h
      have u := Finset.mem_range.mp hi
      apply hf i u
      rintro rfl
      exact h (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (valid C u), invp C u⟩)
  · intro i hi j hj e
    simpa only [ip C (Finset.mem_range.mp hi), ip C (Finset.mem_range.mp hj)] using
      congrArg (ix C) e

variable (A B : BoundedCpx F)
abbrev Family (K : Type) := Int → Nat → Nat → K
noncomputable def blk (r : Int) (f : Family K) (i j : Nat) :=
  if i < (pts B).card ∧ j < (pts A).card ∧ deg B i = deg A j + r then
    f (deg A j) (ix B i) (ix A j) else F.zero

lemma prod (r s : Int) (f g : Family K) (i j : Nat)
    (hi : i < (pts C).card) (hj : j < (pts A).card) :
    mm F (pts B).card (blk B C s g) (blk A B r f) i j =
      if deg C i = deg A j + r + s then
        matSum F (B.dim (deg A j + r)) (fun k =>
          F.mul (g (deg A j + r) (ix C i) k) (f (deg A j) k (ix A j)))
      else F.zero := by
  unfold mm
  rw [blockSum B (deg A j + r) _ (by
    intro k _ h
    simp [blk,h,mz])]
  split
  · rename_i h
    let := cr F
    rw [sm, sm]
    apply Finset.sum_congr rfl
    intro k hk
    have u := Finset.mem_range.mp hk
    simp [blk, hi, hj, poslt B u, dp B u, ip B u, h]
  · rename_i h
    apply sz
    intro k hk
    simp [blk, dp B hk, h, zm]

noncomputable def tw : TwistedCpx F where
  size := (pts C).card
  deg := deg C
  delta := blk C C 1 C.d
  supp := by
    intro i j h
    unfold blk
    split
    · omega
    · rfl
  strict_tri := by
    intro i j h
    unfold blk at h
    split at h
    · rename_i e
      exact earlier C e.1 e.2.1 e.2.2
    · contradiction
  deg_one := by
    intro i j h
    unfold blk at h
    split at h
    · rename_i e
      exact e.2.2
    · contradiction
  mc_eq := by
    intro i j hi hj
    change mm F _ _ _ i j = _
    rw [prod C C C 1 1 C.d C.d i j hi hj]
    split
    · rename_i h
      apply C.d_sq
      · have u := valid C hi
        rw [show deg C i = deg C j + 2 by omega] at u
        exact u
      · exact valid C hj
    · rfl

noncomputable def pack (r : Int) (f : Family K) : TwHom F (tw A) (tw B) r where
  mat := blk A B r f
  supp := by
    intro i j h
    change (pts B).card ≤ i ∨ (pts A).card ≤ j at h
    unfold blk
    split
    · omega
    · rfl
  deg_ok := by
    intro i j h
    unfold blk at h
    split at h
    · rename_i e
      exact e.2.2
    · contradiction

noncomputable def unpack (r : Int) (g : TwHom F (tw A) (tw B) r) (n : Int) (i j : Nat) :=
  if i < B.dim (n+r) ∧ j < A.dim n then g.mat (pos B (n+r) i) (pos A n j) else F.zero

lemma back (r : Int) (g : TwHom F (tw A) (tw B) r) :
    pack A B r (unpack A B r g) = g := by
  suffices (pack A B r (unpack A B r g)).mat = g.mat by
    cases g
    unfold pack
    congr 1
  funext i j
  change blk A B r _ i j = _
  unfold blk
  split
  · rename_i h
    rw [unpack, ← h.2.2, if_pos ⟨valid B h.1,valid A h.2.1⟩, invp B h.1, invp A h.2.1]
  · rename_i h
    symm
    by_contra e
    apply h
    exact ⟨lt_of_not_ge (fun u => e (g.supp i j (.inl u))),
      lt_of_not_ge (fun u => e (g.supp i j (.inr u))),g.deg_ok i j e⟩

lemma diff (r : Int) (f : Family K) (i j : Nat)
    (hi : i < (pts B).card) (hj : j < (pts A).card) :
    twDiffMat F (tw A) (tw B) r (pack A B r f).mat i j =
    if deg B i = deg A j + r + 1 then
      fSub F (matSum F (B.dim (deg A j + r)) fun k =>
        F.mul (B.d (deg A j + r) (ix B i) k) (f (deg A j) k (ix A j)))
      (signTwist F r (matSum F (A.dim (deg A j + 1)) fun k =>
        F.mul (f (deg A j + 1) (ix B i) k) (A.d (deg A j) k (ix A j))))
    else F.zero := by
  change fSub F (mm F (pts B).card (blk B B 1 B.d) (blk A B r f) i j)
    (signTwist F r (mm F (pts A).card (blk A B r f) (blk A A 1 A.d) i j)) = _
  rw [prod B A B r 1 f B.d i j hi hj, prod B A A 1 r A.d f i j hi hj,
    show deg A j + 1 + r = deg A j + r + 1 by omega]
  split
  · rfl
  · simp [signTwist,nz,sub0]

lemma closed (f : Family K) :
    IsTwClosed F (pack A B 0 f) ↔
    ∀ n i j, i < B.dim (n+1) → j < A.dim n →
      matSum F (B.dim n) (fun k => F.mul (B.d n i k) (f n k j)) =
      matSum F (A.dim (n+1)) (fun k => F.mul (f (n+1) i k) (A.d n k j)) := by
  constructor
  · intro h n i j hi hj
    have e := h _ _ (poslt B hi) (poslt A hj)
    rw [diff A B 0 f _ _ (poslt B hi) (poslt A hj)] at e
    simpa [dp B hi,dp A hj,ip B hi,ip A hj,signTwist,sub0] using e
  · intro h i j hi hj
    rw [diff A B 0 f i j hi hj]
    simp only [add_zero]
    split
    · rename_i e
      have u := valid B hi
      rw [e] at u
      exact (sub0 F _ _).mpr (h _ _ _ u (valid A hj))
    · rfl

noncomputable def forward (f : ChainMap F A B) :=
  (⟨pack A B 0 f.f,(closed A B f.f).mpr f.comm⟩ :
    {g : TwHom F (tw A) (tw B) 0 // IsTwClosed F g})

noncomputable def reverse (g : {g : TwHom F (tw A) (tw B) 0 // IsTwClosed F g}) :
    ChainMap F A B where
  f := unpack A B 0 g.val
  supp := by
    intro n i j h
    simp only [unpack,add_zero]
    split
    · omega
    · rfl
  comm := (closed A B _).mp (by rw [back]; exact g.property)

lemma left (f : ChainMap F A B) : reverse A B (forward A B f) = f := by
  suffices (reverse A B (forward A B f)).f = f.f by
    cases f
    unfold reverse
    congr 1
  funext n i j
  change unpack A B 0 (pack A B 0 f.f) n i j = _
  simp only [unpack,add_zero]
  split
  · rename_i h
    simp [pack,blk,poslt B h.1,poslt A h.2,dp B h.1,dp A h.2,ip B h.1,ip A h.2]
  · exact (f.supp n i j (by omega)).symm

lemma hom (f g : ChainMap F A B) :
    ChainHomotopic F f g ↔ TwHomotopic F (forward A B f).val (forward A B g).val := by
  constructor
  · rintro ⟨h,_,e⟩
    refine ⟨pack A B (-1) h, ?_⟩
    intro i j hi hj
    change fSub F (blk A B 0 f.f i j) (blk A B 0 g.f i j) = _
    change i < (pts B).card at hi
    change j < (pts A).card at hj
    rw [diff A B (-1) h i j hi hj]
    by_cases u : deg B i = deg A j
    · have v := valid B hi
      rw [u] at v
      simpa [blk,hi,hj,u,signTwist,fSub,nn,sub_eq_add_neg] using
        e _ _ _ v (valid A hj)
    · simp [blk,u,sub0]
  · rintro ⟨h,e⟩
    refine ⟨unpack A B (-1) h, ?_, ?_⟩
    · intro n i j u
      unfold unpack
      split
      · rename_i v
        rw [show n + -1 = n - 1 by omega] at v
        omega
      · rfl
    · intro n i j hi hj
      have t := e _ _ (poslt B hi) (poslt A hj)
      rw [← back A B (-1) h, diff A B (-1) _ _ _ (poslt B hi) (poslt A hj)] at t
      simpa [forward,pack,blk,poslt B hi,poslt A hj,dp B hi,dp A hj,ip B hi,ip A hj,
        signTwist,fSub,nn,sub_eq_add_neg] using t

variable (F)
lemma point (m : Int) :
    ∃ f : PeriodicMap F (pointPeriodic F) (shiftPeriodicInt F (2*m) (pointPeriodic F)),
      ¬ PeriodicHomotopic F f (zeroPeriodicMap F _ _) := by
  rw [shiftPeriodicInt, if_pos (show 2*m % 2 = 0 by omega)]
  let f : PeriodicMap F (pointPeriodic F) (pointPeriodic F) :=
    { f0 := fun i j => if i = 0 ∧ j = 0 then F.one else F.zero
      f1 := fun _ _ => F.zero
      supp0 := by
        intro i j h
        change 1 ≤ i ∨ 1 ≤ j at h
        split
        · omega
        · rfl
      supp1 := fun _ _ _ => rfl
      comm0 := fun _ _ h _ => absurd h (Nat.not_lt_zero _)
      comm1 := fun _ _ _ h => absurd h (Nat.not_lt_zero _) }
  refine ⟨f, ?_⟩
  rintro ⟨_,_,e,_⟩
  have t := e 0 0 (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
  change fSub F F.one F.zero = F.add F.zero F.zero at t
  rw [F.zero_add,sub0] at t
  exact F.one_ne_zero t

lemma vanish (X Y : BoundedCpx F) :
    ∃ N : Nat, ∀ n : Int, (n > (N : Int) ∨ n < -(N : Int)) →
      ∀ f : ChainMap F X (shiftBounded F n Y),
        ChainHomotopic F f (zeroChainMap F X (shiftBounded F n Y)) := by
  refine ⟨(Y.hi-X.lo).toNat + (X.hi-Y.lo).toNat, ?_⟩
  intro n hn f
  refine ⟨fun _ _ _ => F.zero, fun _ _ _ _ => rfl, ?_⟩
  intro m i j hi hj
  change i < Y.dim (m+n) at hi
  by_cases h : m < X.lo ∨ X.hi < m
  · rw [X.bounded m h] at hj
    omega
  · rw [Y.bounded (m+n) (by omega)] at hi
    omega

lemma twice (X : PeriodicCpx F) : shiftPeriodic F (shiftPeriodic F X) = X := by
  cases X
  simp [shiftPeriodic, nn]

end OMA.Aux_mo_146936
open OMA.Aux_mo_146936

theorem OMA.solution : type_of% @OMA.S_mo_146936.main := by
  refine ⟨fun _ F => square F, ?_, ?_, ?_, ?_⟩
  · intro K F A B
    exact ⟨tw A, tw B, forward A B, reverse A B, left A B,
      fun g => Subtype.ext (back A B 0 g.val), hom A B⟩
  · intro K F
    refine ⟨by simp [dualMul,zm,mz,F.zero_add], ?_, ?_⟩
    · intro h
      rw [simpleResCoboundary,zm]
      exact F.one_ne_zero
    · intro P m hm φ i
      have u := i.isLt
      have v := P.bounded (-m) (by omega)
      omega
  · intro K F
    refine ⟨twice F, point F, vanish F, ?_⟩
    rintro ⟨Φ,s,h⟩
    obtain ⟨N,e⟩ := vanish F (Φ (pointPeriodic F)) (Φ (pointPeriodic F))
    have q := h _ _ (point F (N+1))
    rw [s] at q
    obtain ⟨g,hg⟩ := q
    exact hg (e _ (by omega) g)
  · refine ⟨Fin 2, ⟨⟨0,1,(· + ·),id,(· * ·),id,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
    all_goals decide
