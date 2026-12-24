import OMAReductions.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace MO362233Top
open OMA.S_mo_362233
variable {X: Type}
noncomputable def pl {m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1)): Simplex X m:=
  s ∘ stdSimplex.map f
lemma pl_pl {l m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1))
    (e: Fin (l+1) → Fin (m+1)): pl (pl s f) e = pl s (f ∘ e):=by
  funext x
  simp only [pl,Function.comp_apply]
  rw [← stdSimplex.map_comp_apply]
def fr (p q: ℕ) (i: Fin (p+1)): Fin (p + q+1):=⟨i,by omega⟩
def bk (p q: ℕ) (i: Fin (q+1)): Fin (p + q+1):=⟨p + i,by omega⟩
noncomputable def cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q): Cochain X (p + q):=
  fun s => u (pl s (fr p q)) * v (pl s (bk p q))
lemma sum_split (p q: ℕ) (F: ℕ → ℝ):
    ∑ i: Fin (p + q+1 + 1),F i = ∑ i: Fin (p+1),F i + ∑ j: Fin (q+1),F (p+1 + j):=by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun j => F (p+1 + j)),← Finset.sum_range_add]
  congr 2; omega
theorem delta_cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q) (s: Simplex X (p + q+1)):
    delta (cup u v) s =
      delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) *
          v (pl s fun i: Fin (q+1) => ⟨p+1 + i,by omega⟩) +
        (-1) ^ p * (u (pl s fun i: Fin (p+1) => ⟨i,by omega⟩) *
          delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩)):=by
  have key: ∀ i: Fin (p + q+1 + 1),(-1: ℝ) ^ i.val * cup u v (s ∘ stdSimplex.map i.succAbove)
      = if i.val < p+1 then (-1) ^ i.val *
          (u (pl s fun j: Fin (p+1) => i.succAbove (fr p q j)) *
            v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩))
        else (-1) ^ i.val * (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) *
            v (pl s fun j: Fin (q+1) => i.succAbove (bk p q j))):=by
    intro i
    change _ * (u (pl (pl s i.succAbove) _) * v (pl (pl s i.succAbove) _)) = _
    rw [pl_pl,pl_pl]
    split_ifs with h
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · omega
      · simp only [Fin.val_succ]; omega
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · rfl
      · omega
  let T: ℕ → ℝ:=fun i => if h: i < p + q+1 + 1 then
    (-1: ℝ) ^ i * cup u v (s ∘ stdSimplex.map (Fin.succAbove ⟨i,h⟩)) else 0
  have e1: delta (cup u v) s = ∑ i: Fin (p + q+1 + 1),T i:=by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T,dif_pos i.2]
  have e2: delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) = ∑ i: Fin (p+1),
      (-1: ℝ) ^ i.val * u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) +
      (-1) ^ (p+1) * u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩):=by
    rw [delta,Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp
    · change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp
  have e3: delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩) =
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩) + ∑ i: Fin (q+1),
      (-1: ℝ) ^ (i.val+1) * v (pl s fun j: Fin (q+1) =>
        Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)):=by
    rw [delta,Fin.sum_univ_succ]
    congr 1
    · change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      simp only [Fin.val_zero,pow_zero,one_mul]
      congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove_zero,Fin.val_succ]
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      congr 3
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> simp <;> omega
  rw [e1,sum_split,e2,e3,add_mul,mul_add,mul_add,Finset.sum_mul,Finset.mul_sum,
    Finset.mul_sum]
  have h1: ∑ i: Fin (p+1),T i = ∑ i: Fin (p+1),(-1: ℝ) ^ i.val *
      u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) *
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨i,hi⟩,if_pos i.2,mul_assoc]
  have h2: ∑ i: Fin (q+1),T (p+1 + i) = ∑ i: Fin (q+1),(-1: ℝ) ^ p *
      (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) * ((-1: ℝ) ^ (i.val+1) *
        v (pl s fun j: Fin (q+1) =>
          Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)))):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: p+1 + i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨p+1 + i,hi⟩,if_neg (by simp only; omega)]
    ring
  rw [h1,h2]
  ring
section CupOne
noncomputable def ps {m n: ℕ} (s: Simplex X n) (f: ℕ → ℕ): Simplex X m:=
  pl s fun i => ⟨min (f i) n,by omega⟩
def skip (j i: ℕ): ℕ:=if i < j then i else i+1
lemma ps_congr {m n: ℕ} (s: Simplex X n) {f f': ℕ → ℕ} (h: ∀ t ≤ m,f t = f' t):
    (ps s f: Simplex X m) = ps s f':=by
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  simp only [h i (by omega)]
lemma succAbove_val {n: ℕ} (j: Fin (n+1)) (i: Fin n): (j.succAbove i).val = skip j i:=by
  simp only [Fin.succAbove,skip,Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp
lemma ps_face {m n: ℕ} (s: Simplex X (n+1)) (j: Fin (n+1 + 1)) {f: ℕ → ℕ}
    (hf: ∀ t ≤ m,f t ≤ n):
    (ps (s ∘ stdSimplex.map j.succAbove) f: Simplex X m) = ps s fun t => skip j (f t):=by
  change pl (pl s _) _ = pl s _
  rw [pl_pl]
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  have h:=hf i (by omega)
  simp only [Function.comp_apply,succAbove_val,min_eq_left h]
  rw [min_eq_left]
  unfold skip; split_ifs <;> omega
lemma delta_ps {p n: ℕ} (u: Cochain X p) (s: Simplex X n) (f: ℕ → ℕ):
    delta u (ps s f) = ∑ t ∈ Finset.range (p+1 + 1),
      (-1: ℝ) ^ t * u (ps s fun i => f (skip t i)):=by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (-1: ℝ) ^ t * u (ps s fun i => f (skip t i)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ * u (pl (pl s _) _) = _
  rw [pl_pl]
  refine congrArg (fun g => _ * u (pl s g)) (funext fun i => Fin.ext ?_)
  simp only [Function.comp_apply,succAbove_val]
lemma continuous_ps [TopologicalSpace X] {m n: ℕ} {s: Simplex X n} (hs: Continuous s)
    (f: ℕ → ℕ): Continuous (ps s f: Simplex X m):=
  hs.comp (stdSimplex.continuous_map _)
noncomputable def cup1 {p q: ℕ} (n: ℕ) (u: Cochain X p) (v: Cochain X q): Cochain X n:=
  fun s => ∑ i ∈ Finset.range p,(-1: ℝ) ^ i *
    (u (ps s fun t => if t ≤ i then t else t + q - 1) * v (ps s fun t => i + t))
theorem delta_cup1 {p q n: ℕ} (hn: n+1 = p + q) (hq: Even q)
    (hq0: 0 < q) {u: Cochain X p} {v: Cochain X q}
    {s: Simplex X (n+1)} (hu: ∀ f,delta u (ps s f) = 0) (hv: ∀ f,delta v (ps s f) = 0):
    delta (cup1 n u v) s = v (ps s fun t => t) * u (ps s fun t => q + t) -
      u (ps s fun t => t) * v (ps s fun t => p + t):=by
  let V: ℕ → ℝ:=fun i => v (ps s fun t => i + t)
  let W: ℕ → ℝ:=fun i => u (ps s fun t => if t ≤ i then t else t + q)
  let W': ℕ → ℝ:=fun i => u (ps s fun t => if t < i then t else t + q)
  let α: ℕ → ℕ → ℕ:=fun i t => if t ≤ i then t else t + q - 1
  let A: ℕ → ℕ → ℝ:=fun i t => u (ps s fun x => α i (skip t x))
  let Pi: ℕ → ℝ:=fun i => ∑ t ∈ Finset.range i,(-1: ℝ) ^ t * A i t
  let Qi: ℕ → ℝ:=fun i => ∑ t ∈ Finset.range (p - i),(-1: ℝ) ^ (i+1 + 1 + t) * A i (i+1 + 1 + t)
  have hAi: ∀ i,A i i = W' i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α,skip]; split_ifs <;> omega
  have hAi1: ∀ i,A i (i+1) = W i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α,skip]; split_ifs <;> omega
  have hW: ∀ i,W' (i+1) = W i:=fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    split_ifs <;> omega
  have hcu: ∀ i,i ≤ p → Pi i + (-1) ^ i * W' i + (-1) ^ (i+1) * W i + Qi i = 0:=by
    intro i hi
    have h1:=hu (α i)
    rw [delta_ps,show p+1 + 1 = i+1 + 1 + (p - i) by omega,Finset.sum_range_add,
      Finset.sum_range_succ,Finset.sum_range_succ] at h1
    rw [← hAi,← hAi1]
    exact h1
  have hcv: ∀ i,∑ t ∈ Finset.range q,(-1: ℝ) ^ (t+1) * v (ps s fun x => i + skip (t+1) x)
      = V i - V (i+1):=by
    intro i
    have h1:=hv (fun t => i + t)
    rw [delta_ps,Finset.sum_range_succ,Finset.sum_range_succ'] at h1
    have h2: v (ps s fun x => i + skip 0 x) = V (i+1):=by
      refine congrArg v (ps_congr s fun x _ => ?_)
      simp only [skip]; split_ifs <;> omega
    have h3: v (ps s fun x => i + skip (q+1) x) = V i:=by
      refine congrArg v (ps_congr s fun x hx => ?_)
      simp only [skip]; split_ifs <;> omega
    rw [h2,h3,pow_succ,hq.neg_one_pow] at h1
    linarith
  have hS: ∀ i,i < p → ∑ j ∈ Finset.range (n+1 + 1),(-1: ℝ) ^ j *
      (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t))) =
      Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i:=by
    intro i hi
    rw [show n+1 + 1 = i+1 + q + (p - i) by omega,Finset.sum_range_add,Finset.sum_range_add,
      ← hcv,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1: u (ps s fun t => skip j (α i t)) = A (i+1) j:=by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α,skip]; split_ifs <;> omega
        have h2: v (ps s fun t => skip j (i + t)) = V (i+1):=by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1,h2]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1: u (ps s fun t => skip (i+1 + j) (α i t)) = W i:=by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α,skip]; split_ifs <;> omega
        have h2: v (ps s fun t => skip (i+1 + j) (i + t)) =
            v (ps s fun x => i + skip (j+1) x):=by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1,h2]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1: u (ps s fun t => skip (i+1 + q + j) (α i t)) = A i (i+1 + 1 + j):=by
        refine congrArg u (ps_congr s fun x _ => ?_)
        simp only [α,skip]; split_ifs <;> omega
      have h2: v (ps s fun t => skip (i+1 + q + j) (i + t)) = V i:=by
        refine congrArg v (ps_congr s fun x hx => ?_)
        simp only [skip]; split_ifs <;> omega
      have h3: (-1: ℝ) ^ (i+1 + q + j) = -(-1) ^ (i+1 + 1 + j):=by
        rw [show i+1 + q + j = i+1 + j + q by ring,pow_add _ _ q,hq.neg_one_pow]; ring
      rw [h1,h2,h3]; ring
  have hD: delta (cup1 n u v) s = ∑ i ∈ Finset.range p,(-1: ℝ) ^ i *
      (Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i):=by
    have h1: delta (cup1 n u v) s = ∑ j ∈ Finset.range (n+1 + 1),∑ i ∈ Finset.range p,
        (-1: ℝ) ^ i * ((-1: ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))):=by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range p,(-1: ℝ) ^ i * ((-1: ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cup1,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ps_face s j (f:=fun t => if t ≤ i then t else t + q - 1)
        (fun t ht => by split_ifs <;> omega),ps_face s j (f:=fun t => i + t) (fun t ht => by omega)]
      ring
    rw [h1,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum,hS i (Finset.mem_range.mp hi)]
  let G: ℕ → ℝ:=fun i => W' i * V i + (-1) ^ i * Pi i * V i
  have hG: ∀ m,m ≤ p → ∑ i ∈ Finset.range m,(-1: ℝ) ^ i *
      (Pi (i+1) * V (i+1) + W i * ((-1) ^ i * (V i - V (i+1))) - Qi i * V i) = G 0 - G m:=by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ,ih (by omega)]
      have h1:=hcu m (by omega)
      have h2: ((-1: ℝ) ^ m) * (-1) ^ m = 1:=by rw [← mul_pow]; simp
      simp only [G,hW]
      rw [pow_succ] at h1 ⊢
      linear_combination (-(-1: ℝ) ^ m * V m) * h1 + (W m * (V m - V (m+1)) + W' m * V m - W m * V m) * h2
  rw [hD,hG p le_rfl]
  have h1:=hcu p le_rfl
  have h2: Qi p = 0:=by simp [Qi]
  have h3: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
  have h4: W p = u (ps s fun t => t):=congrArg u (ps_congr s fun x hx => by rw [if_pos hx])
  have h5: W' 0 = u (ps s fun t => q + t):=congrArg u (ps_congr s fun x hx => by simp; ring)
  have h6: V 0 = v (ps s fun t => t):=congrArg v (ps_congr s fun x hx => by simp)
  have h7: G p = W p * V p:=by
    simp only [G]
    rw [h2,pow_succ] at h1
    linear_combination ((-1: ℝ) ^ p * V p) * h1 + (-W' p * V p + W p * V p) * h3
  rw [h7,h4]
  simp only [G]
  rw [h5,h6]
  simp only [Pi,Finset.range_zero,Finset.sum_empty]
  ring
end CupOne
end MO362233Top
namespace MO362233Small
open OMA.S_mo_362233
abbrev D (n: ℕ):=stdSimplex ℝ (Fin n)
abbrev Ch (n p: ℕ):=(Fin p → D n) →₀ ℝ
variable {n p m: ℕ}
noncomputable def aff (v: Fin p → D n) (w: D p): D n:=
  ⟨∑ i,w.1 i • (v i).1,(convex_stdSimplex ℝ (Fin n)).sum_mem (fun i _ => w.2.1 i) w.2.2
    fun i _ => (v i).2⟩
lemma aff_aff (w: Fin p → D n) (v: Fin m → D p) (x: D m):
    aff (fun i => aff w (v i)) x = aff w (aff v x):=by
  apply Subtype.ext
  simp only [aff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,Finset.sum_smul,
    smul_smul]
  exact Finset.sum_comm
lemma continuous_aff (v: Fin p → D n): Continuous (aff v):=by
  refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
noncomputable def ctr (p: ℕ): D (p+1):=
  ⟨fun _ => 1 / (p+1),fun _ => by positivity,by simp; field_simp⟩
noncomputable def vtx (i: Fin p): D p:=⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma aff_vtx (v: Fin p → D n) (i: Fin p): aff v (vtx i) = v i:=by
  apply Subtype.ext
  simp [aff,vtx,Pi.single_apply]
lemma aff_id (x: D p): aff vtx x = x:=by
  apply Subtype.ext
  funext j
  simp [aff,vtx,Pi.single_apply]
noncomputable def bd: Ch n (p+1) →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1
noncomputable def cone (b: D n): Ch n p →ₗ[ℝ] Ch n (p+1):=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1
lemma ch_ext {M: Type*} [AddCommMonoid M] [Module ℝ M] {f g: Ch n p →ₗ[ℝ] M}
    (h: ∀ v,f (Finsupp.single v 1) = g (Finsupp.single v 1)) (c: Ch n p): f c = g c:=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)) c
lemma bd_single (v: Fin (p+1) → D n): bd (Finsupp.single v 1) = ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1:=by simp [bd]
lemma cone_single (b: D n) (v: Fin p → D n):
    cone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1:=by
  simp [cone]
lemma bd_cone0 (b: D n) (c: Ch n 0): bd (cone b c) = c:=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id) (fun v => ?_) c
  simp only [LinearMap.comp_apply,cone_single,bd_single,LinearMap.id_apply]
  simp
lemma bd_cone (b: D n) (c: Ch n (p+1)): bd (cone b c) = c - cone b (bd c):=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id - cone b ∘ₗ bd) (fun v => ?_) c
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,cone_single,bd_single,LinearMap.id_apply,
    map_sum,map_smul]
  rw [Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero,pow_zero,one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have: (Fin.cons b v: Fin (p+1 + 1) → D n) ∘ i.succ.succAbove =
        Fin.cons b (v ∘ i.succAbove):=by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
lemma bd_bd: ∀ {p: ℕ} (c: Ch n (p+1 + 1)),bd (bd c) = 0:=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone0,sub_self,LinearMap.zero_apply]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone,ih,map_zero,sub_zero,sub_self,
      LinearMap.zero_apply]
noncomputable def bar (v: Fin (p+1) → D n): D n:=aff v (ctr p)
noncomputable def sd: ∀ p,Ch n p →ₗ[ℝ] Ch n p
  | 0 => LinearMap.id
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v) (sd p (bd (Finsupp.single v 1)))
noncomputable def T: ∀ p,Ch n p →ₗ[ℝ] Ch n (p+1)
  | 0 => 0
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1)))
lemma sd_single (v: Fin (p+1) → D n): sd (p+1) (Finsupp.single v 1) =
    cone (bar v) (sd p (bd (Finsupp.single v 1))):=by simp [sd]
lemma T_single (v: Fin (p+1) → D n): T (p+1) (Finsupp.single v 1) = cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1))):=by
  simp [T]
lemma bd_sd: ∀ {p: ℕ} (c: Ch n (p+1)),bd (sd (p+1) c) = sd p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone0]; rfl
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone,ih,bd_bd,map_zero,map_zero,sub_zero]; rfl
lemma bd_T: ∀ {p: ℕ} (c: Ch n (p+1)),bd (T (p+1) c) = c - sd (p+1) c - T p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd]
    simp [T,sd]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd,ih,bd_bd,map_zero,sub_zero,sub_self,LinearMap.sub_apply,
      LinearMap.id_apply,LinearMap.comp_apply]
noncomputable def push (w: Fin m → D n): Ch m p →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (fun i => aff w (v i)) 1
lemma push_single (w: Fin m → D n) (v: Fin p → D m):
    push w (Finsupp.single v 1) = Finsupp.single (fun i => aff w (v i)) 1:=by simp [push]
lemma push_bd (w: Fin m → D n) (c: Ch m (p+1)): push w (bd c) = bd (push w c):=by
  refine ch_ext (f:=push w ∘ₗ bd) (g:=bd ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,bd_single,map_sum,map_smul]
  rfl
lemma push_cone (w: Fin m → D n) (b: D m) (c: Ch m p):
    push w (cone b c) = cone (aff w b) (push w c):=by
  refine ch_ext (f:=push w ∘ₗ cone b) (g:=cone (aff w b) ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,cone_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp
lemma push_sd (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (sd p c) = sd p (push w c):=by
  intro p
  induction p with
  | zero => intro c; rfl
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ sd _) (g:=sd _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,sd_single,push_cone,ih,push_bd]
    rw [bar,← aff_aff]; rfl
lemma push_T (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (T p c) = T p (push w c):=by
  intro p
  induction p with
  | zero => intro c; simp [T]
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ T _) (g:=T _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,T_single,push_cone,ih,push_bd,map_sub,push_sd]
    rw [bar,← aff_aff]; rfl
abbrev Hull (v: Fin p → D n): Set (Fin m → D n):={w | ∀ i,w i ∈ Set.range (aff v)}
abbrev Fine (r: ℝ): Set (Fin p → D n):={w | ∀ i j,dist (w i) (w j) ≤ r}
lemma hull_face (v: Fin (p+1) → D n) (i: Fin (p+1)) (x: D p):
    aff (v ∘ i.succAbove) x ∈ Set.range (aff v):=by
  refine ⟨aff (fun j => vtx (i.succAbove j)) x,?_⟩
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma dist_aff {v: Fin p → D n} {y: D n} {r: ℝ} (h: ∀ i,dist (v i) y ≤ r) (x: D p):
    dist (aff v x) y ≤ r:=by
  have:=(convex_closedBall (y: Fin n → ℝ) r).sum_mem (t:=Finset.univ) (w:=x.1)
    (z:=fun i => (v i).1) (fun i _ => x.2.1 i) x.2.2 fun i _ => h i
  exact this
lemma dist_bar {v: Fin (p+1) → D n} {r: ℝ} (h: v ∈ Fine r) (x: D (p+1)):
    dist (aff v x) (bar v) ≤ p / (p+1) * r:=by
  refine dist_aff (fun i => ?_) x
  change dist (v i).1 (bar v).1 ≤ _
  have h1: (v i).1 - (bar v).1 = (1 / (p+1): ℝ) • ∑ j,((v i).1 - (v j).1):=by
    simp only [bar,aff,ctr,Finset.sum_sub_distrib,smul_sub,Finset.smul_sum]
    congr 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    push_cast
    rw [one_div,mul_comm,inv_mul_cancel₀ (by positivity),one_smul]
  rw [dist_eq_norm,h1,norm_smul,Fin.sum_univ_succAbove _ i,sub_self,zero_add,
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun j _ => ?_).trans ?_)
  · rw [← dist_eq_norm]; exact h _ _
  · simp
lemma supp_bd {v: Fin (p+1) → D n} {f: Ch n p →ₗ[ℝ] Ch n m}
    {B: Set (Fin m → D n)}
    (h: ∀ i: Fin (p+1),f (Finsupp.single (v ∘ i.succAbove) 1) ∈ Finsupp.supported ℝ ℝ B):
    f (bd (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ B:=by
  rw [bd_single,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h i)
lemma supp_map {A: Set (Fin p → D n)} {f: Ch n p →ₗ[ℝ] Ch n m} {B: Set (Fin m → D n)}
    (h: ∀ v ∈ A,f (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): f c ∈ Finsupp.supported ℝ ℝ B:=by
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨v,hv,rfl⟩:=hx; exact h v hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
lemma supp_cone {b: D n} {A: Set (Fin p → D n)} {B: Set (Fin (p+1) → D n)}
    (h: ∀ v ∈ A,(Fin.cons b v: Fin (p+1) → D n) ∈ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): cone b c ∈ Finsupp.supported ℝ ℝ B:=
  supp_map (fun v hv => by rw [cone_single]; exact Finsupp.single_mem_supported ℝ _ (h v hv)) hc
lemma supp_sd {r: ℝ} (hr: 0 ≤ r): ∀ {p: ℕ} (v: Fin p → D n),v ∈ Fine r →
    sd p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v ∩ Fine ((p - 1: ℝ) / p * r)):=by
  intro p
  induction p with
  | zero =>
    intro v _
    exact Finsupp.single_mem_supported ℝ _ ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ p ih =>
    intro v hv
    rw [sd_single]
    have h1: ((p: ℝ) - 1) / p * r ≤ p / (p+1) * r:=by
      refine mul_le_mul_of_nonneg_right ?_ hr
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · rw [div_le_div_iff₀ (by exact_mod_cast hp) (by positivity)]; nlinarith
    refine supp_cone (A:=Hull v ∩ Fine (((p: ℝ) - 1) / p * r)) (fun w hw => ?_)
      (supp_bd fun i => ?_)
    · have h2: ∀ i,dist (w i) (bar v) ≤ p / (p+1) * r:=fun i => by
        obtain ⟨x,hx⟩:=hw.1 i
        rw [← hx]; exact dist_bar hv x
      have h3: (((p+1: ℕ): ℝ) - 1) / (p+1: ℕ) = p / (p+1):=by push_cast; ring
      rw [h3]
      refine ⟨fun i => ?_,fun i j => ?_⟩
      · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
        simpa using hw.1 i
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [dist_self]; positivity
        · rw [dist_comm]; simpa using h2 j
        · simpa using h2 i
        · simpa using (hw.2 i j).trans h1
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove) fun a b => hv _ _)
      rintro w ⟨hw,hw'⟩
      refine ⟨fun j => ?_,hw'⟩
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
lemma fine_ex (v: Fin p → D n): ∃ r: ℝ,0 ≤ r ∧ v ∈ Fine r:=
  ⟨∑ i,∑ j,dist (v i) (v j),by positivity,fun i j =>
    (Finset.single_le_sum (f:=fun j => dist (v i) (v j)) (fun _ _ => dist_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j,dist (v i) (v j))
      (fun _ _ => by positivity) (Finset.mem_univ i))⟩
lemma supp_T: ∀ {p: ℕ} (v: Fin p → D n),
    T p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v):=by
  intro p
  induction p with
  | zero => intro v; simp [T]
  | succ p ih =>
    intro v
    rw [T_single]
    refine supp_cone (A:=Hull v) (fun w hw i => ?_)
      (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (supp_bd fun i => ?_))
    · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
      simpa using hw i
    · exact Finsupp.single_mem_supported ℝ _ fun i => ⟨vtx i,aff_vtx v i⟩
    · obtain ⟨r,hr,hv⟩:=fine_ex v
      exact Finsupp.supported_mono Set.inter_subset_left (supp_sd hr v hv)
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove))
      intro w hw j
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
variable {X: Type}
lemma map_eq (f: Fin p → Fin n): (stdSimplex.map f: D p → D n) = aff fun i => vtx (f i):=by
  funext x
  apply Subtype.ext
  funext j
  change FunOnFinite.linearMap ℝ ℝ f x.1 j = _
  simp [aff,vtx,FunOnFinite.linearMap_apply_apply,Pi.single_apply,Finset.sum_filter,eq_comm]
noncomputable def ev (c: (D p → X) → ℝ) (s: D n → X): Ch n p →ₗ[ℝ] ℝ:=
  Finsupp.linearCombination ℝ fun w => c (s ∘ aff w)
lemma ev_single (c: (D p → X) → ℝ) (s: D n → X) (w: Fin p → D n):
    ev c s (Finsupp.single w 1) = c (s ∘ aff w):=by simp [ev]
lemma ev_push (c: (D p → X) → ℝ) (s: D n → X) (w: Fin m → D n) (z: Ch m p):
    ev c (s ∘ aff w) z = ev c s (push w z):=by
  refine ch_ext (f:=ev c _) (g:=ev c s ∘ₗ push w) (fun v => ?_) z
  rw [LinearMap.comp_apply,push_single,ev_single,ev_single]
  exact congrArg c (funext fun x => congrArg s (aff_aff w v x).symm)
lemma ev_zero {c: (D p → X) → ℝ} {s: D n → X} {A: Set (Fin p → D n)}
    (h: ∀ w ∈ A,c (s ∘ aff w) = 0) {z: Ch n p} (hz: z ∈ Finsupp.supported ℝ ℝ A):
    ev c s z = 0:=by
  rw [ev,Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun w hw => by simp only [h w (hz hw),smul_zero]
lemma ev_bd [TopologicalSpace X] {k: ℕ} {c: Cochain X k} (hc: Cocycle c) {s: D n → X}
    (hs: Continuous s) (z: Ch n (k+1 + 1)): ev c s (bd z) = 0:=by
  refine ch_ext (f:=ev c s ∘ₗ bd) (g:=0) (fun v => ?_) z
  rw [LinearMap.comp_apply,bd_single,map_sum,LinearMap.zero_apply,
    ← hc (s ∘ aff v) (hs.comp (continuous_aff v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
noncomputable def sdi (N: ℕ): Ch n p → Ch n p:=(sd p)^[N]
lemma sdi_succ (N: ℕ) (c: Ch n p): sdi (N+1) c = sd p (sdi N c):=
  Function.iterate_succ_apply' _ _ _
noncomputable def dm: ℕ → Ch n p → Ch n (p+1)
  | 0,_ => 0
  | N+1,c => dm N c + T p (sdi N c)
lemma sdi_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n p,∀ c,sdi N c = f c:=by
  induction N with
  | zero => exact ⟨LinearMap.id,fun c => rfl⟩
  | succ N ih => obtain ⟨f,hf⟩:=ih; exact ⟨sd p ∘ₗ f,fun c => by rw [sdi_succ,hf]; rfl⟩
lemma dm_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n (p+1),∀ c,dm N c = f c:=by
  induction N with
  | zero => exact ⟨0,fun c => rfl⟩
  | succ N ih =>
    obtain ⟨f,hf⟩:=ih
    obtain ⟨g,hg⟩:=sdi_lin (n:=n) (p:=p) N
    exact ⟨f + T p ∘ₗ g,fun c => by rw [dm,hf,hg]; rfl⟩
lemma bd_sdi (N: ℕ) (c: Ch n (p+1)): bd (sdi N c) = sdi N (bd c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,bd_sd,ih]
lemma bd_dm (N: ℕ) (c: Ch n (p+1)): bd (dm N c) = c - sdi N c - dm N (bd c):=by
  induction N with
  | zero => simp [dm,sdi]
  | succ N ih => rw [dm,dm,map_add,ih,bd_T,sdi_succ,bd_sdi]; abel
lemma push_sdi (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (sdi N c) = sdi N (push w c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,push_sd,ih]
lemma push_dm (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (dm N c) = dm N (push w c):=by
  induction N with
  | zero => simp [dm]
  | succ N ih => rw [dm,dm,map_add,ih,push_T,push_sdi]
def Small (𝒰: Set (Set X)) (s: D p → X): Prop:=∃ U ∈ 𝒰,∀ x,s x ∈ U
lemma supp_sdi {r: ℝ} (hr: 0 ≤ r) {v: Fin (p+1) → D n} (hv: v ∈ Fine r) (N: ℕ):
    sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Fine (((p: ℝ) / (p+1)) ^ N * r)):=by
  induction N with
  | zero => exact Finsupp.single_mem_supported ℝ _ (by simpa using hv)
  | succ N ih =>
    rw [sdi_succ]
    refine supp_map (fun w hw => ?_) ih
    refine Finsupp.supported_mono ?_ (supp_sd (by positivity) w hw)
    rintro u ⟨-,hu⟩ i j
    refine (hu i j).trans (le_of_eq ?_)
    push_cast
    ring
lemma small_of_fine [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {s: D n → X} (hs: Continuous s) (v: Fin (p+1) → D n):
    ∃ m,∀ N ≥ m,
      sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} ∧
      T _ (sdi N (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)}:=by
  obtain ⟨δ,hδ,h1⟩:=lebesgue_number_lemma_of_metric_sUnion (s:=(Set.univ: Set (D n)))
    (c:=(s ⁻¹' ·) '' 𝒰) isCompact_univ
    (by rintro _ ⟨U,hU,rfl⟩; exact (ho U hU).preimage hs)
    (fun x _ => by obtain ⟨U,hU,hx⟩:=hc (s x); exact ⟨_,⟨U,hU,rfl⟩,hx⟩)
  obtain ⟨r,hr,hv⟩:=fine_ex v
  have h2: Filter.Tendsto (fun N: ℕ => ((p: ℝ) / (p+1)) ^ N * r) Filter.atTop (nhds (0 * r)):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_const r
  rw [zero_mul] at h2
  obtain ⟨m,hm⟩:=Filter.eventually_atTop.1 (h2.eventually_lt_const hδ)
  have h3: ∀ N ≥ m,∀ w ∈ (Fine (((p: ℝ) / (p+1)) ^ N * r): Set (Fin (p+1) → D n)),
      ∀ {q: ℕ} (w': Fin q → D n),(∀ i,w' i ∈ Set.range (aff w)) → Small 𝒰 (s ∘ aff w'):=by
    intro N hN w hw q w' hw'
    obtain ⟨_,⟨U,hU,rfl⟩,h4⟩:=h1 (w 0) trivial
    refine ⟨U,hU,fun x => h4 (lt_of_le_of_lt (dist_aff (fun i => ?_) x) (hm N hN))⟩
    obtain ⟨y,hy⟩:=hw' i
    rw [← hy]
    exact dist_aff (fun j => hw j 0) y
  refine ⟨m,fun N hN => ⟨Finsupp.supported_mono (fun w hw => ?_) (supp_sdi hr hv N),
    supp_map (fun w hw => Finsupp.supported_mono (fun w' hw' => ?_) (supp_T w)) (supp_sdi hr hv N)⟩⟩
  · exact h3 N hN w hw w fun i => ⟨vtx i,aff_vtx w i⟩
  · exact h3 N hN w hw w' hw'
theorem small_acyclic [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {k: ℕ} {c: Cochain X (k+1)} (hd: Cocycle c)
    (h0: ∀ s,Continuous s → Small 𝒰 s → c s = 0):
    ∃ b: Cochain X k,(∀ s,Continuous s → Small 𝒰 s → b s = 0) ∧
      ∀ s,Continuous s → delta b s = c s:=by
  have hz: ∀ {n: ℕ} {s: D n → X},Continuous s → ∀ {z},
      z ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} → ev c s z = 0:=fun hs _ h =>
    ev_zero (fun w hw => h0 _ (hs.comp (continuous_aff w)) hw) h
  have h1: ∀ s: Simplex X k,∃ m,Continuous s → ∀ N ≥ m,
      ev c s (dm N (Finsupp.single vtx 1)) = ev c s (dm m (Finsupp.single vtx 1)):=by
    intro s
    by_cases hs: Continuous s
    · obtain ⟨m,hm⟩:=small_of_fine ho hc hs (vtx: Fin (k+1) → D (k+1))
      refine ⟨m,fun _ N hN => ?_⟩
      induction N,hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => rw [dm,map_add,ih,hz hs (hm N hN).2,add_zero]
    · exact ⟨0,fun h => absurd h hs⟩
  choose m hm using h1
  refine ⟨fun s => ev c s (dm (m s) (Finsupp.single vtx 1)),fun s hs hsm => ?_,fun s hs => ?_⟩
  · refine ev_zero (A:=Set.univ) (fun w _ => h0 _ (hs.comp (continuous_aff w)) ?_)
      (by simp [Finsupp.supported_univ])
    obtain ⟨U,hU,h⟩:=hsm
    exact ⟨U,hU,fun x => h _⟩
  · obtain ⟨M,hM⟩:=small_of_fine ho hc hs (vtx: Fin (k+1 + 1) → D (k+1 + 1))
    let N:=M + ∑ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove)
    have hN: ∀ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove) ≤ N:=fun i =>
      (Finset.single_le_sum (f:=fun i: Fin (k + 2) => m (s ∘ stdSimplex.map i.succAbove))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    obtain ⟨f,hf⟩:=dm_lin (n:=k+1 + 1) (p:=k+1) N
    have h2: delta (fun s => ev c s (dm (m s) (Finsupp.single vtx 1))) s =
        ev c s (dm N (bd (Finsupp.single vtx 1))):=by
      rw [hf,bd_single,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3: Continuous (s ∘ stdSimplex.map i.succAbove: Simplex X k):=by
        rw [map_eq]; exact hs.comp (continuous_aff _)
      beta_reduce
      rw [← hm _ h3 N (hN i),map_smul,map_smul,smul_eq_mul,← hf]
      congr 1
      rw [map_eq,ev_push,push_dm,push_single]
      simp only [aff_vtx]
      rfl
    have h4:=bd_dm N (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))
    have h5: dm N (bd (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))) =
        Finsupp.single vtx 1 - sdi N (Finsupp.single vtx 1) - bd (dm N (Finsupp.single vtx 1)):=by
      rw [h4]; abel
    rw [h2,h5,map_sub,map_sub,ev_bd hd hs,hz hs (hM N (Nat.le_add_right _ _)).1,ev_single]
    simp only [sub_zero]
    exact congrArg c (funext fun x => congrArg s (aff_id x))
end MO362233Small
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q r m n l: ℕ}
noncomputable def δ: Cochain X p →ₗ[ℝ] Cochain X (p+1) where
  toFun:=delta
  map_add' u v:=by
    funext s; simp only [delta,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a u:=by
    funext s
    simp only [delta,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
lemma delta_ev (c: Cochain X p) (s: D n → X) (w: Fin (p+1 + 1) → D n):
    delta c (s ∘ aff w) = ev c s (bd (Finsupp.single w 1)):=by
  rw [bd_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma δ_apply (c: Cochain X p) (s: Simplex X (p+1)):
    δ c s = ∑ i: Fin (p + 2),(-1: ℝ) ^ i.val * c (s ∘ stdSimplex.map i.succAbove):=rfl
lemma ev_delta (c: Cochain X p) (s: D n → X) (z: Ch n (p+1 + 1)):
    ev (delta c) s z = ev c s (bd z):=
  ch_ext (f:=ev (delta c) s) (g:=ev c s ∘ₗ bd) (fun w => by
    rw [ev_single,delta_ev]; rfl) z
@[simp] lemma δδ (c: Cochain X p): δ (δ c) = 0:=by
  funext s
  have h: s = s ∘ aff vtx:=funext fun x => congrArg s (aff_id x).symm
  change delta (delta c) s = 0
  rw [h,delta_ev,ev_delta,bd_bd,map_zero]
noncomputable def cu (n: ℕ): Cochain X p →ₗ[ℝ] Cochain X q →ₗ[ℝ] Cochain X n:=
  LinearMap.mk₂ ℝ (fun u v s => u (ps s fun t => t) * v (ps s fun t => p + t))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
lemma cu_apply (u: Cochain X p) (v: Cochain X q) (s: Simplex X n):
    cu n u v s = u (ps s fun t => t) * v (ps s fun t => p + t):=rfl
lemma ps_ps (s: Simplex X n) (f g: ℕ → ℕ) (h: ∀ t ≤ l,g t ≤ m):
    (ps (ps s f: Simplex X m) g: Simplex X l) = ps s fun t => f (g t):=by
  refine (pl_pl _ _ _).trans (congrArg (pl s) (funext fun i => Fin.ext ?_))
  simp only [Function.comp_apply,min_eq_left (h i (by omega))]
lemma ps_id (s: Simplex X n): ps s (fun t => t) = s:=by
  funext x
  have: (fun i: Fin (n+1) => (⟨min (i: ℕ) n,by omega⟩: Fin (n+1))) = id:=
    funext fun i => Fin.ext (min_eq_left (by omega))
  simp only [ps,pl,this,Function.comp_apply,stdSimplex.map_id_apply]
lemma cu_assoc (u: Cochain X p) (v: Cochain X q) (w: Cochain X r) (hm: m = p + q)
    (hl: l = q + r) (hn: n = p + q + r): cu n (cu m u v) w = cu n u (cu l v w):=by
  funext s
  simp only [cu_apply]
  rw [ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),
    mul_assoc,hm]
  simp only [add_assoc]
lemma δ_cu (hn: n = p + q) (u: Cochain X p) (v: Cochain X q):
    δ (cu n u v) = cu (n+1) (δ u) v + (-1: ℝ) ^ p • cu (n+1) u (δ v):=by
  subst hn
  funext s
  have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q+1),
      (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
    congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
  have h1:=delta_cup u v s
  have h2: cup u v = cu (p + q) u v:=by
    funext s
    have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q),
        (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
      congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
    rw [cu_apply,h _ (by omega),h _ (by omega)]
    rfl
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,cu_apply,smul_eq_mul]
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl
noncomputable def cut (A: Set X): Cochain X p →ₗ[ℝ] Cochain X p where
  toFun c s:=A.indicator 1 (s (vtx 0)) * c s
  map_add' _ _:=funext fun _ => mul_add _ _ _
  map_smul' _ _:=funext fun _ => mul_left_comm _ _ _
lemma cut_apply (A: Set X) (c: Cochain X p) (s: Simplex X p):
    cut A c s = A.indicator 1 (s (vtx 0)) * c s:=rfl
lemma cut_compl (A: Set X) (c: Cochain X p): cut A c + cut Aᶜ c = c:=by
  funext s
  simp only [Pi.add_apply,cut_apply,← add_mul]
  by_cases h: s (vtx 0) ∈ A <;> simp [h]
noncomputable def chi (A: Set X): Cochain X 0:=cut A fun _ => 1
lemma ps_vtx (s: Simplex X n) (f: ℕ → ℕ): (ps s f: Simplex X m) (vtx 0) =
    s (vtx ⟨min (f 0) n,by omega⟩):=by
  change s (stdSimplex.map _ _) = _
  rw [map_eq,aff_vtx]; rfl
lemma cu_chi (A: Set X) (c: Cochain X p): cu p (chi A) c = cut A c:=by
  funext s
  simp only [chi,cut_apply,cu_apply,ps_vtx,mul_one,zero_add,ps_id]
  congr 3
lemma δ_cut (A: Set X) (c: Cochain X p):
    δ (cut A c) = cu (p+1) (δ (chi A)) c + cut A (δ c):=by
  rw [← cu_chi,δ_cu (by omega),cu_chi]; simp
noncomputable def pull (g: Y → X): Cochain X p →ₗ[ℝ] Cochain Y p where
  toFun c s:=c (g ∘ s)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma δ_pull (g: Y → X) (c: Cochain X p): δ (pull g c) = pull g (δ c):=rfl
lemma pull_cu (g: Y → X) (u: Cochain X p) (v: Cochain X q):
    pull g (cu n u v) = cu n (pull g u) (pull g v):=rfl
variable [TopologicalSpace X] [TopologicalSpace Y]
def Van (c: Cochain X p) (x: X): Prop:=
  ∃ U,IsOpen U ∧ x ∈ U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c s = 0
def V (O: Set X): Submodule ℝ (Cochain X p) where
  carrier:={c | ∀ x ∈ O,Van c x}
  add_mem' {a b} ha hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=ha x hx
    obtain ⟨U',hU',hxU',h'⟩:=hb x hx
    exact ⟨U ∩ U',hU.inter hU',⟨hxU,hxU'⟩,fun s hs hst => by
      rw [Pi.add_apply,h s hs fun t => (hst t).1,h' s hs fun t => (hst t).2,add_zero]⟩
  zero_mem' _ _:=⟨univ,isOpen_univ,trivial,fun _ _ _ => rfl⟩
  smul_mem' a b hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=hb x hx
    exact ⟨U,hU,hxU,fun s hs hst => by rw [Pi.smul_apply,h s hs hst,smul_zero]⟩
lemma V_mono {O O': Set X} (h: O ⊆ O'): (V O': Submodule ℝ (Cochain X p)) ≤ V O:=
  fun _ hc x hx => hc x (h hx)
lemma V_sub {O O': Set X} {c: Cochain X p} (hc: c ∈ V O') (h: ∀ x ∈ O,x ∈ O'): c ∈ V O:=
  V_mono h hc
lemma V_pt {c: Cochain X p} {x: X}: c ∈ V {x} ↔ Van c x:=
  ⟨fun h => h x rfl,fun h y hy => by rwa [mem_singleton_iff.1 hy]⟩
lemma V_union {O O': Set X} {c: Cochain X p} (h: c ∈ V O) (h': c ∈ V O'): c ∈ V (O ∪ O'):=
  fun x hx => hx.elim (h x) (h' x)
lemma V_δ {O: Set X} {c: Cochain X p} (h: c ∈ V O): δ c ∈ V O:=fun x hx => by
  obtain ⟨U,hU,hxU,h⟩:=h x hx
  refine ⟨U,hU,hxU,fun s hs hst => ?_⟩
  rw [δ_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (hs.comp (stdSimplex.continuous_map _)) fun t => hst _,mul_zero]
lemma V_cul {O: Set X} {u: Cochain X p} (h: u ∈ V O) (v: Cochain X q): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,zero_mul]⟩
lemma V_cur {O: Set X} (u: Cochain X p) {v: Cochain X q} (h: v ∈ V O): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,mul_zero]⟩
lemma V_cut {O: Set X} (A: Set X) {c: Cochain X p} (h: c ∈ V O): cut A c ∈ V O:=by
  rw [← cu_chi]; exact V_cur _ h
lemma V_cut_compl (A: Set X) (c: Cochain X p): cut A c ∈ V (closure A)ᶜ:=fun x hx =>
  ⟨(closure A)ᶜ,isClosed_closure.isOpen_compl,hx,fun s _ hst => by
    rw [cut_apply,indicator_of_notMem fun h => hst _ (subset_closure h),zero_mul]⟩
lemma V_cut' {O A: Set X} {c: Cochain X p} (h: c ∈ V (O ∩ closure A)): cut A c ∈ V O:=
  V_mono (fun x hx => by
    by_cases h: x ∈ closure A
    exacts [Or.inl ⟨hx,h⟩,Or.inr h]) (V_union (V_cut A h) (V_cut_compl A c))
lemma V_pull {O: Set X} {c: Cochain X p} (h: c ∈ V O) {g: Y → X} {O': Set Y} (hO': IsOpen O')
    (hg: ContinuousOn g O'): pull g c ∈ V (O' ∩ g ⁻¹' O):=fun y hy => by
  obtain ⟨U,hU,hxU,h⟩:=h _ hy.2
  refine ⟨O' ∩ g ⁻¹' U,hg.isOpen_inter_preimage hO' hU,⟨hy.1,hxU⟩,fun s hs hst => ?_⟩
  exact h _ (hg.comp_continuous hs fun t => (hst t).1) fun t => (hst t).2
lemma V_open {c: Cochain X p}: ∃ O,IsOpen O ∧ c ∈ V O ∧ ∀ x,Van c x → x ∈ O:=by
  refine ⟨{x | Van c x},isOpen_iff_forall_mem_open.2 ?_,fun x hx => hx,fun x hx => hx⟩
  rintro x ⟨U,hU,hx,h⟩
  exact ⟨U,fun y hy => ⟨U,hU,hy,h⟩,hU,hx⟩
noncomputable def Cy (O S: Set X) (p: ℕ): Submodule ℝ (Cochain X p):=V (O \ S) ⊓ (V O).comap δ
noncomputable def Ex (O S: Set X): ∀ p,Submodule ℝ (Cochain X p)
  | 0 => V O
  | _ + 1 => V O ⊔ (V (O \ S)).map δ
lemma mem_Ex {O S: Set X} {c: Cochain X (p+1)}:
    c ∈ Ex O S (p+1) ↔ ∃ b ∈ V (O \ S),c - δ b ∈ V O:=by
  rw [Ex,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,by simpa using hy⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_,h,_,⟨b,hb,rfl⟩,by simp⟩
lemma V_le_Ex (O S: Set X): ∀ p,V O ≤ Ex O S p
  | 0 => le_rfl
  | _ + 1 => le_sup_left
lemma Ex_le_Cy (O S: Set X): ∀ p,Ex O S p ≤ Cy O S p
  | 0 => fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩
  | p+1 => sup_le (fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩) (by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨V_δ hb,by simp⟩)
lemma Ex_mono {O S S': Set X} (h: O ∩ S ⊆ S'): ∀ p,Ex O S p ≤ Ex O S' p
  | 0 => le_rfl
  | _ + 1 => sup_le_sup_left (Submodule.map_mono (V_mono (O:=O \ S') (O':=O \ S) fun _ hx =>
      ⟨hx.1,fun hS => hx.2 (h ⟨hx.1,hS⟩)⟩)) _
theorem lift {S: Set X} (hS: IsClosed S): ∀ {p: ℕ} {c: Cochain X p},c ∈ Cy univ S p →
    ∃ c': Cochain X p,Cocycle c' ∧ (∀ s,Continuous s → (∀ t,s t ∉ S) → c' s = 0) ∧
      c' - c ∈ Ex univ S p:=by
  classical
  intro p c hc
  obtain ⟨hc1,hc2⟩:=hc
  obtain ⟨c₁,h1,h2⟩: ∃ c₁: Cochain X p,Cocycle c₁ ∧ c₁ - c ∈ V univ:=by
    let 𝒰: Set (Set X):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → δ c s = 0}
    let c₀: Cochain X p:=fun s => if Small 𝒰 s then c s else 0
    have h0: ∀ s: Simplex X (p+1),Continuous s → Small 𝒰 s → δ c₀ s = 0:=by
      rintro s hs ⟨U,hU,h⟩
      rw [← hU.2 s hs h,δ_apply,δ_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos ⟨U,hU,fun t => h _⟩)
    have h3: ∀ x,∃ U ∈ 𝒰,x ∈ U:=fun x => by
      obtain ⟨U,hU,hx,h⟩:=hc2 x trivial; exact ⟨U,⟨hU,h⟩,hx⟩
    obtain ⟨e,he,he'⟩:=small_acyclic (fun U hU => hU.1) h3
      (fun s _ => congrFun (δδ c₀) s) h0
    refine ⟨c₀ - e,fun s hs => ?_,fun x _ => ?_⟩
    · change δ (c₀ - e) s = 0
      rw [map_sub,Pi.sub_apply,sub_eq_zero]; exact (he' s hs).symm
    · obtain ⟨U,hU,hx⟩:=h3 x
      refine ⟨U,hU.1,hx,fun s hs h => ?_⟩
      rw [Pi.sub_apply,Pi.sub_apply,he s hs ⟨U,hU,h⟩]
      simp only [c₀]
      rw [if_pos ⟨U,hU,h⟩,sub_zero,sub_self]
  have h3: c₁ ∈ V Sᶜ:=by
    have:=(V Sᶜ).add_mem (V_mono (subset_univ _) h2)
      (V_mono (O':=univ \ S) (fun x hx => ⟨trivial,hx⟩) hc1)
    simpa using this
  let ι: ↥Sᶜ → X:=Subtype.val
  have hι: Continuous ι:=continuous_subtype_val
  let 𝒱: Set (Set ↥Sᶜ):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c₁ (ι ∘ s) = 0}
  have h4: ∀ x,∃ U ∈ 𝒱,x ∈ U:=fun x => by
    obtain ⟨U,hU,hx,h⟩:=h3 x.1 x.2
    exact ⟨ι ⁻¹' U,⟨hU.preimage hι,fun s hs hst => h _ (hι.comp hs) hst⟩,hx⟩
  cases p with
  | zero =>
    refine ⟨c₁,h1,fun s hs hst => ?_,h2⟩
    obtain ⟨U,hU,hx⟩:=h4 ⟨s (vtx 0),hst _⟩
    refine hU.2 (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _) fun t => ?_
    have: t = vtx 0:=Subsingleton.elim _ _
    rw [this]; exact hx
  | succ p =>
    obtain ⟨b,hb,hb'⟩:=small_acyclic (c:=pull ι c₁) (fun U hU => hU.1) h4
      (fun s hs => h1 (ι ∘ s) (hι.comp hs)) (fun s hs ⟨U,hU,h⟩ => hU.2 s hs h)
    let b': Cochain X p:=fun s => if h: ∀ t,s t ∉ S then b fun t => ⟨s t,h t⟩ else 0
    have h5: b' ∈ V (univ \ S):=fun x hx => by
      obtain ⟨U,hU,hxU⟩:=h4 ⟨x,hx.2⟩
      refine ⟨ι '' U,hS.isOpen_compl.isOpenMap_subtype_val _ hU.1,⟨_,hxU,rfl⟩,fun s hs hst => ?_⟩
      have h: ∀ t,s t ∉ S:=fun t => by obtain ⟨y,_,hy⟩:=hst t; rw [← hy]; exact y.2
      simp only [b']
      rw [dif_pos h]
      refine hb _ (hs.subtype_mk _) ⟨U,hU,fun t => ?_⟩
      obtain ⟨y,hy,hy'⟩:=hst t
      convert hy
      exact Subtype.ext hy'.symm
    refine ⟨c₁ - δ b',fun s hs => ?_,fun s hs hst => ?_,mem_Ex.2 ⟨-b',neg_mem h5,?_⟩⟩
    · change δ (c₁ - δ b') s = 0
      rw [map_sub,δδ,sub_zero]; exact h1 s hs
    · rw [Pi.sub_apply,sub_eq_zero]
      refine (hb' (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _)).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      have h6: ∀ t,(s ∘ stdSimplex.map i.succAbove) t ∉ S:=fun t => hst _
      simp only [b']
      rw [dif_pos h6]; rfl
    · convert h2 using 1
      rw [map_neg]; abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q r m n l k: ℕ}
noncomputable def Q: ∀ p,(Fin p → D n) → (Fin p → D n) → Ch n (p+1)
  | 0,_,_ => 0
  | p+1,a,b => cone (a 0) (Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove))
lemma bd_Q: ∀ (p: ℕ) (a b: Fin (p+1) → D n),bd (Q (p+1) a b) =
    Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove):=by
  intro p
  induction p with
  | zero =>
    intro a b
    have: ∀ i: Fin (0+1),b ∘ i.succAbove = a ∘ i.succAbove:=fun i => Subsingleton.elim _ _
    rw [Q,bd_cone]
    simp [Q,this,bd_single]
  | succ p ih =>
    intro a b
    let φ: Ch (p+1 + 1) p →ₗ[ℝ] Ch n (p+1):=Finsupp.linearCombination ℝ fun w =>
      Q p (fun i => aff a (w i)) (fun i => aff b (w i))
    have h: φ (bd (bd (Finsupp.single vtx 1))) = 0:=by rw [bd_bd,map_zero]
    suffices hz: bd (Finsupp.single b 1 - Finsupp.single a 1 - ∑ i: Fin (p+1 + 1),
        (-1: ℝ) ^ (i: ℕ) • Q (p+1) (a ∘ i.succAbove) (b ∘ i.succAbove)) = 0 by
      rw [Q,bd_cone,hz,map_zero,sub_zero]
    rw [map_sub,map_sub,map_sum,bd_single,bd_single]
    simp only [map_smul,ih,smul_sub,Finset.sum_sub_distrib]
    rw [show ∀ x y z: Ch n (p+1),x - y - (x - y - z) = z by intros; abel]
    simp only [bd_single,map_sum,map_smul,φ,Finsupp.linearCombination_single,one_smul,
      Function.comp_apply,aff_vtx] at h
    exact h
lemma push_Q (w: Fin m → D n): ∀ (p: ℕ) (a b: Fin p → D m),
    push w (Q p a b) = Q p (fun i => aff w (a i)) (fun i => aff w (b i)):=by
  intro p
  induction p with
  | zero => intro a b; simp [Q]
  | succ p ih =>
    intro a b
    simp only [Q,push_cone,map_sub,map_sum,map_smul,push_single,ih]
    rfl
noncomputable def sl (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (w: D m): Y × ℝ:=
  (s (aff u w),∑ j,w.1 j * h j)
lemma sl_aff (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (f: Fin l → Fin m):
    sl s u h ∘ aff (fun i => vtx (f i)) = sl s (fun i => u (f i)) fun i => h (f i):=by
  funext w
  refine Prod.ext (congrArg s ?_) ?_
  · rw [← aff_aff]; simp only [aff_vtx]
  · simp only [sl,Function.comp_apply,aff,vtx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
lemma sl_const (s: D n → Y) (t: ℝ): sl s vtx (fun _ => t) = fun w => (s w,t):=by
  funext w
  refine Prod.ext (congrArg s (aff_id w)) ?_
  simp only [sl,← Finset.sum_mul,w.2.2,one_mul]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma continuous_sl {s: D n → Y} (hs: Continuous s) (u: Fin m → D n) (h: Fin m → ℝ):
    Continuous (sl s u h):=
  (hs.comp (continuous_aff u)).prodMk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
lemma Ex_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S'): ∀ {p: ℕ} {c: Cochain X p},c ∈ Ex O S p →
      pull g c ∈ Ex O' S' p
  | 0,_,hc => V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hc hO' hg)
  | p+1,c,hc => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
    exact mem_Ex.2 ⟨pull g b,V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hb hO' hg),
      V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hb' hO' hg)⟩
lemma Cy_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S') {c: Cochain X p} (hc: c ∈ Cy O S p):
    pull g c ∈ Cy O' S' p:=
  ⟨V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hc.1 hO' hg),
    V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull (c:=δ c) hc.2 hO' hg)⟩
theorem hom {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t₀ t₁: ℝ): pull (fun y => (y,t₁)) c - pull (fun y => (y,t₀)) c ∈ Ex univ K p:=by
  obtain ⟨c',h1,h2,h3⟩:=lift (hK.prod isClosed_univ) hc
  suffices h: pull (fun y => (y,t₁)) c' - pull (fun y => (y,t₀)) c' ∈ Ex univ K p by
    have h4: ∀ t: ℝ,pull (fun y => (y,t)) (c' - c) ∈ Ex univ K p:=fun t =>
      Ex_pull (g:=fun y: Y => (y,t)) (O':=univ) (S':=K) (O:=univ) (S:=K ×ˢ univ)
        isOpen_univ (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial)
        (fun x hx => hx.2.1) h3
    have:=(Ex univ K p).add_mem ((Ex univ K p).sub_mem h (h4 t₁)) (h4 t₀)
    simpa using this
  let u: ∀ N,Fin (N + N) → D N:=fun N => Fin.append vtx vtx
  let ht: ∀ N,Fin (N + N) → ℝ:=fun N => Fin.append (fun _ => t₀) fun _ => t₁
  let a: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.castAdd N i)
  let b: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.natAdd N i)
  have key: ∀ s: Simplex Y p,Continuous s → c' (fun w => (s w,t₁)) - c' (fun w => (s w,t₀)) =
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) * ev c' (sl s (u _) (ht _))
        (Q p (a _ ∘ i.succAbove) (b _ ∘ i.succAbove)):=by
    intro s hs
    have h4:=ev_bd h1 (continuous_sl hs (u (p+1)) (ht (p+1))) (Q (p+1) (a _) (b _))
    rw [bd_Q,map_sub,map_sub,ev_single,ev_single,sub_eq_zero,map_sum] at h4
    simp only [map_smul,smul_eq_mul] at h4
    rw [← h4]
    simp only [a,b]
    rw [sl_aff,sl_aff]
    simp only [u,ht,Fin.append_left,Fin.append_right,sl_const]
  cases p with
  | zero =>
    refine fun x _ => ⟨univ,isOpen_univ,trivial,fun s hs _ => ?_⟩
    refine (key s hs).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [Q,map_zero,mul_zero]
  | succ k =>
    let B: Cochain Y k:=fun s => ev c' (sl s (u _) (ht _)) (Q (k+1) (a _) (b _))
    refine mem_Ex.2 ⟨B,fun x hx => ⟨Kᶜ,hK.isOpen_compl,hx.2,fun s hs hst => ?_⟩,fun x _ =>
      ⟨univ,isOpen_univ,trivial,fun s hs _ => sub_eq_zero.2 ((key s hs).trans ?_)⟩⟩
    · refine ev_zero (A:=univ) (fun w _ => h2 _ ((continuous_sl hs _ _).comp (continuous_aff w))
        fun t ht => hst _ ht.1) (by simp [Finsupp.supported_univ])
    · rw [δ_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      let f: Fin (k+1 + (k+1)) → Fin (k+1 + 1 + (k+1 + 1)):=
        Fin.append (fun j => Fin.castAdd _ (i.succAbove j)) fun j => Fin.natAdd _ (i.succAbove j)
      have h5: sl (s ∘ stdSimplex.map i.succAbove) (u (k+1)) (ht (k+1)) =
          sl s (u _) (ht _) ∘ aff fun j => vtx (f j):=by
        have h6: ∀ j,ht (k+1) j = ht (k+1 + 1) (f j):=fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp only [ht,f,Fin.append_left,Fin.append_right]
        rw [sl_aff,map_eq]
        funext w
        refine Prod.ext (congrArg s ?_) (by simp only [sl,h6])
        rw [← aff_aff]
        refine congrArg (fun g => aff g w) (funext fun j => ?_)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [u,f,Fin.append_left,Fin.append_right,aff_vtx]
      simp only [B]
      rw [h5,ev_push,push_Q]
      simp only [a,b,aff_vtx,f,Fin.append_left,Fin.append_right,Function.comp_def]
lemma hom_map {F: Y × ℝ → X} (hF: Continuous F) {S: Set X} {K: Set Y} (hK: IsClosed K)
    (hS: ∀ y t,F (y,t) ∈ S → y ∈ K) {c: Cochain X p} (hc: c ∈ Cy univ S p) (t₀ t₁: ℝ):
    pull (fun y => F (y,t₁)) c - pull (fun y => F (y,t₀)) c ∈ Ex univ K p:=
  hom hK (Cy_pull (g:=F) (O:=univ) (O':=univ) (S:=S) (S':=K ×ˢ univ) isOpen_univ
    hF.continuousOn (fun _ _ => trivial)
    (fun y hy => ⟨hS _ _ hy.2,trivial⟩) hc) t₀ t₁
lemma slice {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t: ℝ): c - pull (fun y => (y.1,t)) c ∈ Ex univ (K ×ˢ univ) p:=by
  have:=hom_map (F:=fun y: (Y × ℝ) × ℝ => (y.1.1,t + y.2 * (y.1.2 - t))) (by fun_prop)
    (K:=K ×ˢ univ) (hK.prod isClosed_univ) (fun y t h => ⟨h.1,trivial⟩) hc 0 1
  simp only [zero_mul,one_mul,add_zero,add_sub_cancel] at this
  exact this
lemma slice_on {K: Set Y} (hK: IsClosed K) {I: Set ℝ} (hI: IsOpen I) {κ κ': ℝ → ℝ}
    (h1: Continuous κ) (h2: ContinuousOn κ' I) (h3: ∀ t,κ t ∈ I) (h4: ∀ t ∈ I,κ (κ' t) = t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ I) (K ×ˢ univ) p) {t: ℝ} (ht: t ∈ I):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ I) (K ×ˢ univ) p:=by
  have h5:=slice hK (Cy_pull (g:=fun y: Y × ℝ => (y.1,κ y.2)) (O':=univ)
    (O:=univ ×ˢ I) (S:=K ×ˢ univ) (S':=K ×ˢ univ) isOpen_univ (by fun_prop) (fun y _ => ⟨trivial,h3 _⟩)
    (fun y hy => ⟨hy.2.1,trivial⟩) hc) (κ' t)
  have h6:=Ex_pull (g:=fun y: Y × ℝ => (y.1,κ' y.2)) (O':=univ ×ˢ I) (S':=K ×ˢ univ)
    (O:=univ) (S:=K ×ˢ univ) (isOpen_univ.prod hI) (continuous_fst.continuousOn.prodMk
      (h2.comp continuous_snd.continuousOn fun y hy => hy.2)) (fun _ _ => trivial)
    (fun y hy => ⟨hy.2.1,trivial⟩) h5
  have h7: c - pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c ∈ V (univ ×ˢ I):=fun x hx =>
    ⟨_,isOpen_univ.prod hI,hx,fun s _ hs => by
      have: (fun y: Y × ℝ => (y.1,κ (κ' y.2))) ∘ s = s:=funext fun t =>
        Prod.ext rfl (h4 _ (hs t).2)
      change c s - c (_ ∘ s) = 0
      rw [this,sub_self]⟩
  have h8:=(Ex _ _ p).add_mem h6 (V_le_Ex _ (K ×ˢ univ) p h7)
  convert h8 using 1
  have h9: pull (fun y: Y × ℝ => (y.1,κ' y.2)) (pull (fun y: Y × ℝ => (y.1,κ' t))
      (pull (fun y: Y × ℝ => (y.1,κ y.2)) c)) = pull (fun y => (y.1,t)) c:=by
    change pull (fun y: Y × ℝ => (y.1,κ (κ' t))) c = _
    rw [h4 t ht]
  rw [map_sub,h9]
  change _ = pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c - _ + (c - _)
  abel
lemma slice_lt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: t < a)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Iio a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Iio a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Iio (κ:=fun x => a - Real.exp x) (κ':=fun x => Real.log (a - x))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma slice_gt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: a < t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Ioi a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Ioi a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Ioi (κ:=fun x => a + Real.exp x) (κ':=fun x => Real.log (x - a))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma extend {O S A: Set X} (hA: closure A ⊆ O): ∀ {p: ℕ} {e: Cochain X p},e ∈ Ex O S p →
    ∃ e',δ e' = 0 ∧ e' ∈ V (univ \ (S ∩ closure A)) ∧ e - e' ∈ V (interior A)
  | 0,e,he => ⟨0,map_zero _,zero_mem _,by
      rw [sub_zero]; exact V_mono ((interior_subset.trans subset_closure).trans hA) he⟩
  | p+1,e,he => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine ⟨δ (cut A b),δδ _,V_δ fun x hx => ?_,?_⟩
    · by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,fun hS => hx.2 ⟨hS,h⟩⟩
      · exact V_cut_compl A b x h
    · have h1: δ (cut Aᶜ b) ∈ V (interior A):=V_δ (V_mono
        (by rw [closure_compl,compl_compl]) (V_cut_compl Aᶜ b))
      have h2:=(V _).add_mem (V_mono ((interior_subset.trans subset_closure).trans hA) hb') h1
      convert h2 using 1
      have h3:=congrArg δ (cut_compl A b)
      rw [map_add] at h3
      rw [← h3]; abel
lemma V_one {O: Set X} (hO: IsOpen O) {c: Cochain X p} (h: ∀ s,(∀ t,s t ∈ O) → c s = 0):
    c ∈ V O:=fun _ hx => ⟨O,hO,hx,fun s _ => h s⟩
lemma cut_one {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∈ A) (c: Cochain X p):
    cut A c s = c s:=by rw [cut_apply,indicator_of_mem h]; simp
lemma cut_zero {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∉ A) (c: Cochain X p):
    cut A c s = 0:=by rw [cut_apply,indicator_of_notMem h,zero_mul]
abbrev up: Set (Y × ℝ):={y | 0 < y.2}
noncomputable abbrev θ: Cochain (Y × ℝ) 1:=δ (chi up)
lemma cut_up (c: Cochain (Y × ℝ) p) {a: ℝ} (ha: 0 ≤ a):
    cut up c ∈ V (univ ×ˢ Iio (-a)) ∧ c - cut up c ∈ V (univ ×ˢ Ioi a):=
  ⟨V_one (isOpen_univ.prod isOpen_Iio) fun s hs => cut_zero (A:=up) (fun h => by
      have h1: 0 < (s (vtx 0)).2:=h
      have h2: (s (vtx 0)).2 < -a:=(hs (vtx 0)).2
      linarith) c,
    V_one (isOpen_univ.prod isOpen_Ioi) fun s hs => by
      rw [Pi.sub_apply,cut_one (A:=up) (ha.trans_lt (hs _).2),sub_self]⟩
theorem thom_surj {K: Set Y} (hK: IsClosed K) {a: ℝ} (ha: 0 ≤ a): ∀ {p: ℕ}
    {z: Cochain (Y × ℝ) p},z ∈ Cy univ (K ×ˢ Icc (-a) a) p → match p,z with
      | 0,z => z ∈ V univ
      | k+1,z => ∃ v ∈ Cy univ K k,∃ a' ≥ 0,
          z - cu (k+1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a') a') (k+1):=by
  intro p z hz
  have hz1: z ∈ Cy univ (K ×ˢ univ) p:=⟨V_sub hz.1 fun x hx => ⟨trivial,fun h =>
    hx.2 ⟨h.1,trivial⟩⟩,hz.2⟩
  have hi: ∀ t: ℝ,Continuous fun y: Y => (y,t):=fun t => by fun_prop
  have hsl: ∀ {q} {c: Cochain (Y × ℝ) q} {O: Set (Y × ℝ)} (t: ℝ),c ∈ V O → (∀ y,(y,t) ∈ O) →
      pull (fun y => (y,t)) c ∈ V univ:=fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (hi t).continuousOn) fun y _ => ⟨trivial,hO y⟩
  have hpr: ∀ {q} {c: Cochain Y q} {O: Set Y},c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ: Set ℝ)):=fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial,hy.1⟩
  have h0: pull (fun y => (y,-a - 1)) z ∈ V univ:=hsl _ hz.1 fun y => ⟨trivial,fun h => by
    have:=h.2.1; simp only at this; linarith⟩
  have h1:=slice hK hz1 (-a - 1)
  have h2: z ∈ Ex univ (K ×ˢ univ) p:=by
    have:=(Ex univ (K ×ˢ univ) p).add_mem h1 (V_le_Ex _ _ _
      (V_sub (hpr h0) fun y _ => ⟨trivial,trivial⟩))
    convert this using 1
    change z = z - pull (fun y => (y.1,-a - 1)) z + pull (fun y => (y.1,-a - 1)) z
    abel
  cases p with
  | zero => exact h2
  | succ k =>
    obtain ⟨e,he,he'⟩:=mem_Ex.1 h2
    let u:=pull (fun y => (y,-a - 1)) e
    have hu: u ∈ Cy univ K k:=⟨V_sub (V_pull he isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,by
        have:=(V univ).sub_mem h0 (hsl (-a - 1) he' fun y => trivial)
        rw [map_sub,sub_sub_cancel] at this; exact this⟩
    let e₁:=e - pull Prod.fst u
    have h3: z - δ e₁ ∈ V univ:=by
      have:=(V univ).add_mem he' (V_sub (hpr hu.2) fun y _ => ⟨trivial,trivial⟩)
      convert this using 1
      simp only [e₁,map_sub]
      change _ = _ + δ (pull Prod.fst u); abel
    have h4: e₁ ∈ V (univ \ (K ×ˢ univ)):=sub_mem he
      (V_sub (hpr hu.1) fun y hy => ⟨⟨trivial,fun h => hy.2 ⟨h,trivial⟩⟩,trivial⟩)
    have h5: ∀ {O: Set (Y × ℝ)},z ∈ V O → δ e₁ ∈ V O:=fun hO => by
      have:=sub_mem hO (V_mono (subset_univ _) h3)
      rwa [sub_sub_cancel] at this
    have hO: ∀ {I: Set ℝ},(∀ t ∈ I,t ∉ Icc (-a) a) → e₁ ∈ Cy (univ ×ˢ I) (K ×ˢ univ) k:=
      fun hI => ⟨V_sub h4 fun x hx => ⟨trivial,hx.2⟩,
        h5 (V_sub hz.1 fun x hx => ⟨trivial,fun h => hI _ hx.2 h.2⟩)⟩
    have h6:=slice_lt hK (a:=-a) (t:=-a - 1) (by linarith)
      (hO fun t ht h => absurd h.1 (not_le.2 ht))
    have h7: pull (fun y: Y × ℝ => (y.1,-a - 1)) e₁ = 0:=by
      funext s
      exact sub_self (e fun t => ((s t).1,-a - 1))
    rw [h7,sub_zero] at h6
    let v:=pull (fun y => (y,a+1)) e₁
    have hv: v ∈ Cy univ K k:=⟨V_sub (V_pull h4 isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,hsl (c:=δ e₁) (a+1)
        (h5 hz.1) fun y => ⟨trivial,fun h => by have:=h.2.2; simp only at this; linarith⟩⟩
    have h8:=slice_gt hK (a:=a) (t:=a+1) (by linarith)
      (hO fun t ht h => absurd h.2 (not_le.2 ht))
    obtain ⟨f,hf1,hf2,hf3⟩:=extend (A:=univ ×ˢ Iic (-a - 1)) (by
      rw [(isClosed_univ.prod isClosed_Iic).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Iio]; have: t ≤ _:=ht; linarith) h6
    obtain ⟨g,hg1,hg2,hg3⟩:=extend (A:=univ ×ˢ Ici (a+1)) (by
      rw [(isClosed_univ.prod isClosed_Ici).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Ioi]; have: _ ≤ t:=ht; linarith) h8
    rw [(isClosed_univ.prod isClosed_Iic).closure_eq] at hf2
    rw [(isClosed_univ.prod isClosed_Ici).closure_eq] at hg2
    rw [interior_prod_eq,interior_univ,interior_Iic] at hf3
    rw [interior_prod_eq,interior_univ,interior_Ici] at hg3
    let P:=pull (Prod.fst: Y × ℝ → Y) v
    have hP: P ∈ V (Kᶜ ×ˢ (univ: Set ℝ)):=
      V_sub (hpr hv.1) fun y hy => ⟨⟨trivial,hy.1⟩,trivial⟩
    have hc:=cut_up P (a:=a+1) (by linarith)
    refine ⟨v,hv,a+1,by linarith,mem_Ex.2 ⟨e₁ - cut up P - f - g,fun x hx => ?_,?_⟩⟩
    · by_cases hxK: x.1 ∈ K
      · rcases not_and_or.1 fun h: -(a+1) ≤ x.2 ∧ x.2 ≤ a+1 => hx.2 ⟨hxK,h⟩ with h | h
        · have h: x.2 < -a - 1:=by linarith [not_le.1 h]
          have h9:=sub_mem (sub_mem hf3 (V_sub hc.1 fun y hy => ⟨trivial,by
            have: y.2 < _:=hy.2; rw [mem_Iio]; linarith⟩)) (V_sub hg2 fun y hy => ⟨trivial,fun h => by
              have h1: a+1 ≤ y.2:=h.2.2; have h2: y.2 < -a - 1:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          abel
        · have h: a+1 < x.2:=not_le.1 h
          have h9:=sub_mem (add_mem hg3 hc.2) (V_sub hf2 fun y hy => ⟨trivial,fun h => by
              have h1: y.2 ≤ -a - 1:=h.2.2; have h2: a+1 < y.2:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          change _ = e₁ - P - g + (P - cut up P) - f
          abel
      · have h10: ∀ {q: ℕ} {S: Set ℝ} {c: Cochain (Y × ℝ) q},
            c ∈ V (univ \ (K ×ˢ univ ∩ univ ×ˢ S)) → c ∈ V {x}:=fun hc =>
          V_pt.2 (hc x ⟨trivial,fun h => hxK h.1.1⟩)
        exact V_pt.1 (sub_mem (sub_mem (sub_mem (V_pt.2 (h4 x ⟨trivial,fun h => hxK h.1⟩))
          (V_cut _ (V_pt.2 (hP x ⟨hxK,trivial⟩)))) (h10 hf2)) (h10 hg2))
    · have h11: δ P ∈ V univ:=V_sub (hpr hv.2) fun y _ => ⟨trivial,trivial⟩
      have:=add_mem h3 (V_cut up h11)
      convert this using 1
      simp only [map_sub,δ_cut,hf1,hg1,sub_zero,e₁,P]
      abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q m n k: ℕ}
def one: Cochain X 0:=fun _ => 1
lemma cu_one (c: Cochain X p): cu p one c = c:=by
  funext s; simp only [cu_apply,one,one_mul,zero_add,ps_id]
lemma one_cu (c: Cochain X p): cu p c one = c:=by
  funext s; simp only [cu_apply,one,mul_one,ps_id]
lemma δ_const (γ: ℝ): δ (fun _ => γ: Cochain X p) = fun _ => if Even p then 0 else γ:=by
  funext s
  rw [δ_apply,← Finset.sum_mul,Fin.sum_neg_one_pow]
  by_cases h: Even p <;> simp [h,parity_simps]
lemma δ_one: δ (one: Cochain X 0) = 0:=
  (δ_const 1).trans (funext fun _ => if_pos (by simp))
noncomputable def ω: ∀ n,(Fin n → Cochain X 0) → Cochain X n
  | 0,_ => one
  | n+1,a => cu (n+1) (δ (a 0)) (ω n fun i => a i.succ)
lemma δ_ω: ∀ (n: ℕ) (a: Fin n → Cochain X 0),δ (ω n a) = 0
  | 0,_ => δ_one
  | n+1,a => by rw [ω,δ_cu (by omega),δδ,δ_ω n]; simp
lemma pull_ω (g: Y → X): ∀ (n: ℕ) (a: Fin n → Cochain X 0),
    pull g (ω n a) = ω n fun i => pull g (a i)
  | 0,_ => rfl
  | n+1,a => by rw [ω,pull_cu,pull_ω g n,ω,δ_pull]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma V_ω {O: Set X}: ∀ {n: ℕ} {a: Fin n → Cochain X 0} (j: Fin n),δ (a j) ∈ V O → ω n a ∈ V O
  | 0,_,j,_ => j.elim0
  | n+1,a,j,h => by
    rw [ω]
    refine Fin.cases (fun h => V_cul h _) (fun j h => V_cur _ (V_ω (a:=fun i => a i.succ) j h)) j h
lemma Ex_sub {O O' S: Set X} (h: O' ⊆ O): ∀ p,Ex O S p ≤ Ex O' S p
  | 0 => V_mono h
  | _ + 1 => sup_le_sup (V_mono h) (Submodule.map_mono (V_mono fun _ hx => ⟨h hx.1,hx.2⟩))
lemma cu_Ex_l {O O' S S': Set X} (hm: m = p + q) {e: Cochain X p} (he: e ∈ Ex O S' p)
    {z: Cochain X q} (hz: δ z ∈ V O') (h: ∀ x ∈ O',Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')):
    cu m e z ∈ Ex O' S m:=by
  have key: ∀ {l} {c: Cochain X p},c ∈ V O → cu l c z ∈ V O':=fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cur _ (V_pt.2 h)) fun h => V_cul (V_pt.2 (hc x h.1)) _)
  cases p with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ p =>
    obtain ⟨m,rfl⟩: ∃ l,m = l+1:=⟨p + q,by omega⟩
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine mem_Ex.2 ⟨cu m b z,fun x hx => V_pt.1 ((h x hx.1).elim (fun h => V_cur _ (V_pt.2 h))
      fun h => V_cul (V_pt.2 (hb x ⟨h.1,h.2 hx.2⟩)) _),?_⟩
    have:=sub_mem (key (l:=m+1) hb') (Submodule.smul_mem _ ((-1: ℝ) ^ p)
      (V_cur (n:=m+1) b hz))
    convert this using 1
    rw [δ_cu (by omega),map_sub,LinearMap.sub_apply]; abel
lemma cu_Ex_r {O O' S S': Set X} (hm: m = p + q) {e: Cochain X q} (he: e ∈ Ex O S' q)
    {z: Cochain X p} (hz: δ z ∈ V O') (h: ∀ x ∈ O',Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')):
    cu m z e ∈ Ex O' S m:=by
  have key: ∀ {l} {c: Cochain X q},c ∈ V O → cu l z c ∈ V O':=fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cul (V_pt.2 h) _) fun h => V_cur _ (V_pt.2 (hc x h.1)))
  cases q with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ q =>
    obtain ⟨m,rfl⟩: ∃ l,m = l+1:=⟨p + q,by omega⟩
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine mem_Ex.2 ⟨(-1: ℝ) ^ p • cu m z b,Submodule.smul_mem _ _ fun x hx =>
      V_pt.1 ((h x hx.1).elim (fun h => V_cul (V_pt.2 h) _)
      fun h => V_cur _ (V_pt.2 (hb x ⟨h.1,h.2 hx.2⟩))),?_⟩
    have:=sub_mem (key (l:=m+1) hb') (Submodule.smul_mem _ ((-1: ℝ) ^ p)
      (V_cul (n:=m+1) hz b))
    convert this using 1
    have h2: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
    rw [map_smul,δ_cu (by omega),map_sub,smul_add,smul_smul,h2,one_smul]; abel
lemma ω_diff {O: Set X}: ∀ (n: ℕ) (a a': Fin n → Cochain X 0) (r κ: Fin n → ℝ) {S: Set X},
    (∀ x ∈ O,x ∉ S → ∀ i,Van (a i - r i • a' i - κ i • one) x ∨
      ∃ j ≠ i,Van (δ (a j)) x ∧ Van (δ (a' j)) x) → ω n a - (∏ i,r i) • ω n a' ∈ Ex O S n
  | 0,a,a',r,κ,S,h => by simp [ω]
  | n+1,a,a',r,κ,S,h => by
    have h1:=ω_diff n (fun i => a i.succ) (fun i => a' i.succ) (fun i => r i.succ)
      (fun i => κ i.succ) (S:=S ∪ {x | Van (δ (a 0)) x}) fun x hx hS i => by
        refine (h x hx (fun h => hS (Or.inl h)) i.succ).imp id ?_
        rintro ⟨j,hj,h1,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 (show j ≠ 0 by
          rintro rfl; exact hS (Or.inr h1))
        exact ⟨j,fun h => hj (h ▸ rfl),h1,h2⟩
    have h2:=cu_Ex_r (m:=n+1) (z:=δ (a 0)) (S:=S) (O':=O) (by omega) h1 (by simp)
      fun x hx => or_iff_not_imp_left.2 fun h => ⟨hx,fun hS hS' => hS'.elim hS h⟩
    have h3: cu (n+1) (δ (a 0) - r 0 • δ (a' 0)) (ω n fun i => a' i.succ) ∈ Ex O S (n+1):=by
      refine mem_Ex.2 ⟨cu n (a 0 - r 0 • a' 0 - κ 0 • one) (ω n fun i => a' i.succ),fun x hx => ?_,?_⟩
      · refine V_pt.1 ((h x hx.1 hx.2 0).elim (fun h => V_cul (V_pt.2 h) _) ?_)
        rintro ⟨j,hj,-,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 hj
        exact V_cur _ (V_ω (a:=fun i => a' i.succ) j (V_pt.2 h2))
      · rw [δ_cu (by omega),δ_ω]
        simp [δ_one]
    have h4:=add_mem h2 (Submodule.smul_mem _ (∏ i: Fin n,r i.succ) h3)
    convert h4 using 1
    rw [ω,ω,Fin.prod_univ_succ,map_sub,map_sub,map_smul,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_sub,smul_smul,mul_comm (r 0)]
    abel
abbrev po (f: X → ℝ): Set X:={x | 0 < f x}
lemma chi_pos {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: 0 < f x): Van (chi (po f) - one) x:=
  ⟨N ∩ f ⁻¹' Ioi 0,hf.isOpen_inter_preimage hN isOpen_Ioi,⟨hx,h⟩,fun s _ hs => by
    rw [Pi.sub_apply,chi,cut_one (A:=po f) (hs _).2]; exact sub_self _⟩
lemma chi_neg {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x < 0): Van (chi (po f)) x:=
  ⟨N ∩ f ⁻¹' Iio 0,hf.isOpen_inter_preimage hN isOpen_Iio,⟨hx,h⟩,fun s _ hs =>
    cut_zero (A:=po f) (fun h => by
      have h1: 0 < f (s (vtx 0)):=h
      have h2: f (s (vtx 0)) < 0:=(hs (vtx 0)).2
      linarith) _⟩
lemma chi_ne {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x ≠ 0): Van (δ (chi (po f))) x:=by
  rcases lt_or_gt_of_ne h with h | h
  · exact V_pt.1 (V_δ (V_pt.2 (chi_neg hN hf hx h)))
  · have:=V_δ (V_pt.2 (chi_pos hN hf hx h))
    rw [map_sub,δ_one,sub_zero] at this
    exact V_pt.1 this
noncomputable abbrev Ω (f: X → E n): Cochain X n:=ω n fun i => chi (po fun x => f x i)
lemma pull_Ω (g: Y → X) (f: X → E n): pull g (Ω f) = Ω fun y => f (g y):=by
  rw [Ω,pull_ω]; rfl
lemma V_Ω {f: X → E n} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N):
    Ω f ∈ V (N \ {x | f x = 0}):=fun x hx => by
  obtain ⟨j,hj⟩:=Function.ne_iff.1 hx.2
  exact V_pt.1 (V_ω j (V_pt.2 (chi_ne hN ((continuous_apply j).comp_continuousOn hf) hx.1 hj)))
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X]
lemma const_Ex (x₀: X) (γ: ℝ) (h: (fun _ => γ: Cochain X (k+1)) ∈ Cy univ univ (k+1)):
    (fun _ => γ: Cochain X (k+1)) ∈ Ex univ univ (k+1):=by
  by_cases hk: Even k
  · have h1: δ (fun _ => γ: Cochain X (k+1)) = fun _ => γ:=by
      rw [δ_const]; simp [hk,parity_simps]
    have h2:=h.2
    change δ _ ∈ V univ at h2
    rw [h1] at h2
    obtain ⟨U,_,hU,h3⟩:=h2 x₀ trivial
    have h4: γ = 0:=h3 (fun _ => x₀) continuous_const fun _ => hU
    rw [h4]; exact zero_mem _
  · refine mem_Ex.2 ⟨fun _ => γ,fun x hx => absurd trivial hx.2,?_⟩
    rw [δ_const,if_neg hk,sub_self]; exact zero_mem _
lemma contr {c: Cochain (E n) p} (hc: c ∈ Cy univ univ p):
    c - (fun _ => c fun _ => 0) ∈ Ex univ univ p:=by
  have:=hom_map (F:=fun y: E n × ℝ => y.2 • y.1) (S:=univ) (K:=univ) (by fun_prop)
    isClosed_univ (fun _ _ _ => trivial) hc 0 1
  simp only [one_smul,zero_smul] at this
  exact this
lemma contr_pos {c: Cochain (E n) (k+1)} (hc: c ∈ Cy univ univ (k+1)):
    c ∈ Ex univ univ (k+1):=by
  have h1:=contr hc
  have h2:=const_Ex (0: E n) (c fun _ => 0) (by
    have:=sub_mem hc (Ex_le_Cy _ _ _ h1)
    rwa [sub_sub_cancel] at this)
  have:=add_mem h1 h2
  rwa [sub_add_cancel] at this
end
def bx (n: ℕ) (a: ℝ): Set (E n):={x | ∀ i,x i ∈ Icc (-a) a}
lemma bx_closed (n: ℕ) (a: ℝ): IsClosed (bx n a):=by
  simp only [bx,setOf_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
lemma bx_mono {a b: ℝ} (h: a ≤ b): bx n a ⊆ bx n b:=fun _ hx i =>
  ⟨by linarith [(hx i).1],(hx i).2.trans h⟩
lemma bx_zero {a: ℝ}: bx 0 a = univ:=eq_univ_of_forall fun _ i => i.elim0
noncomputable def ωq (n q: ℕ): Cochain (E n) q:=
  if h: n = q then h ▸ Ω (fun x: E n => x) else 0
lemma ωq_self (n: ℕ): ωq n n = Ω (fun x: E n => x):=by simp [ωq]
abbrev glu (y: E n × ℝ): E (n+1):=Fin.cons y.2 y.1
abbrev spl (x: E (n+1)): E n × ℝ:=(Fin.tail x,x 0)
lemma pull_glu: pull glu (Ω fun x: E (n+1) => x) =
    cu (n+1) θ (pull Prod.fst (Ω fun x: E n => x)):=by
  rw [Ω,pull_ω,pull_Ω]; rfl
lemma pull_ωq: pull glu (ωq (n+1) (k+1)) = cu (k+1) θ (pull Prod.fst (ωq n k)):=by
  by_cases h: n = k
  · subst h; rw [ωq_self,ωq_self,pull_glu]
  · simp [ωq,h]
lemma cont_glu: Continuous (glu: E n × ℝ → E (n+1)):=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using continuous_snd
    · change Continuous fun y: E n × ℝ => y.1 i; fun_prop
lemma cont_spl: Continuous (spl: E (n+1) → E n × ℝ):=
  (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply 0)
lemma glu_spl (x: E (n+1)): glu (spl x) = x:=Fin.cons_self_tail x
lemma glu_bx {a: ℝ} {y: E n × ℝ}: glu y ∈ bx (n+1) a ↔ y ∈ bx n a ×ˢ Icc (-a) a:=by
  constructor
  · exact fun h => ⟨fun i => by simpa [glu] using h i.succ,by simpa [glu] using h 0⟩
  · intro h i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using h.2
    · simpa [glu] using h.1 i
lemma θ_off {x: Y × ℝ} [TopologicalSpace Y] (h: x.2 ≠ 0): Van θ x:=
  chi_ne (f:=Prod.snd) isOpen_univ continuous_snd.continuousOn trivial h
theorem box: ∀ (n q: ℕ) (a: ℝ),0 ≤ a → ∀ z: Cochain (E n) q,z ∈ Cy univ (bx n a) q →
    ∃ a' ≥ 0,∃ r: ℝ,z - r • ωq n q ∈ Ex univ (bx n a') q:=by
  intro n
  induction n with
  | zero =>
    intro q a _ z hz
    rw [bx_zero] at hz
    refine ⟨0,le_rfl,z fun _ => 0,?_⟩
    rw [bx_zero]
    cases q with
    | zero =>
      have: (z fun _ => 0) • ωq 0 0 = fun _ => z fun _ => 0:=by
        rw [ωq_self]; funext s; simp [ω,one]
      rw [this]; exact contr hz
    | succ q => simpa [ωq] using contr_pos hz
  | succ n ih =>
    intro q a ha z hz
    have h1: pull glu z ∈ Cy univ (bx n a ×ˢ Icc (-a) a) q:=
      Cy_pull (O:=univ) (S:=bx (n+1) a) isOpen_univ cont_glu.continuousOn (fun _ _ => trivial)
        (fun y hy => glu_bx.1 hy.2) hz
    have h2:=thom_surj (bx_closed n a) ha h1
    have h3: pull spl (pull glu z) = z:=by
      funext s; change z _ = _; congr 1; funext t; exact glu_spl _
    have back: ∀ {a': ℝ} {c: Cochain (E n × ℝ) q},c ∈ Ex univ (bx n a' ×ˢ Icc (-a') a') q →
        pull spl c ∈ Ex univ (bx (n+1) a') q:=fun {a' c} hc =>
      Ex_pull (O:=univ) (S:=bx n a' ×ˢ Icc (-a') a') isOpen_univ cont_spl.continuousOn
        (fun _ _ => trivial) (fun x hx => by rw [← glu_spl x]; exact glu_bx.2 hx.2) hc
    cases q with
    | zero =>
      refine ⟨a,ha,0,?_⟩
      rw [zero_smul,sub_zero,← h3]
      exact back h2
    | succ k =>
      obtain ⟨v,hv,a₁,ha₁,h4⟩:=h2
      obtain ⟨a₂,ha₂,r,h5⟩:=ih k a ha v hv
      refine ⟨max a₁ (max a a₂),le_max_of_le_left ha₁,r,?_⟩
      have hA: a₁ ≤ max a₁ (max a a₂):=le_max_left _ _
      have hB: a₂ ≤ max a₁ (max a a₂):=(le_max_right _ _).trans (le_max_right _ _)
      have hC: a ≤ max a₁ (max a a₂):=(le_max_left _ _).trans (le_max_right _ _)
      have h6:=Ex_pull (g:=(Prod.fst: E n × ℝ → E n)) (O':=univ) (S':=bx n a₂ ×ˢ univ)
        (O:=univ) (S:=bx n a₂) isOpen_univ continuous_fst.continuousOn (fun _ _ => trivial)
        (fun x hx => ⟨hx.2,trivial⟩) h5
      have h7:=cu_Ex_r (m:=k+1) (z:=(θ: Cochain (E n × ℝ) 1)) (O':=univ)
        (S:=bx n a₂ ×ˢ Icc (-a₂) a₂) (by omega) h6 (by simp) fun x _ => by
          by_cases hx: x.2 = 0
          · exact Or.inr ⟨trivial,fun h h' => h ⟨h'.1,by rw [hx]; exact ⟨by linarith,ha₂⟩⟩⟩
          · exact Or.inl (θ_off hx)
      have h8: ∀ {b c: ℝ},b ≤ c → bx n a ×ˢ Icc (-b) b ⊆ bx n a ×ˢ Icc (-c) c:=fun h =>
        prod_mono_right (Icc_subset_Icc (by linarith) h)
      have h9:=add_mem (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂)))
          (fun x hx => ⟨bx_mono hC hx.2.1,(h8 hA hx.2).2⟩) _ h4)
        (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂))) (fun x hx => ⟨bx_mono hB hx.2.1,Icc_subset_Icc (by linarith) hB hx.2.2⟩) _ h7)
      have h10:=back h9
      convert h10 using 1
      rw [map_sub,map_smul,map_sub,map_smul,← pull_ωq,sub_add_sub_cancel,map_sub,map_smul,h3]
      congr 2
      funext s; symm; change ωq _ _ _ = _; congr 1; funext t; exact glu_spl _
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X]
lemma V_cut_int (A: Set X) (c: Cochain X p): cut Aᶜ c ∈ V (interior A):=
  V_sub (V_cut_compl Aᶜ c) fun x hx => by rwa [closure_compl,compl_compl]
lemma glob {O S A: Set X} (hS: S ⊆ interior A) (hA: closure A ⊆ O) {z: Cochain X q}
    (hz: z ∈ V (univ \ O)) (h: z ∈ Ex O S q): z ∈ Ex univ S q:=by
  have hu: ∀ {c: Cochain X q},c ∈ V O → c ∈ V (univ \ O) → c ∈ V univ:=fun h h' =>
    V_sub (V_union h h') fun x _ => by by_cases hx: x ∈ O <;> simp [hx]
  cases q with
  | zero => exact hu h hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 h
    have h1: cut A b ∈ V (univ \ S):=fun x hx => by
      by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,hx.2⟩
      · exact V_cut_compl A b x h
    have h2: cut Aᶜ b ∈ V O:=fun x hx => by
      by_cases h: x ∈ S
      · exact V_cut_int A b x (hS h)
      · exact V_cut _ hb x ⟨hx,h⟩
    refine mem_Ex.2 ⟨cut A b,h1,hu ?_ (sub_mem hz (V_δ (V_sub h1 fun x hx =>
      ⟨trivial,fun h => hx.2 (hA (subset_closure (interior_subset (hS h))))⟩)))⟩
    have:=add_mem hb' (V_δ h2)
    convert this using 1
    have h3:=congrArg δ (cut_compl A b)
    rw [map_add] at h3; rw [← h3]; abel
structure Cell (O: Set X) (φ: X → E n) (ψ: E n → X): Prop where
  op: IsOpen O
  cφ: ContinuousOn φ O
  cψ: Continuous ψ
  mem: ∀ y,ψ y ∈ O
  l: ∀ y,φ (ψ y) = y
  r: ∀ x ∈ O,ψ (φ x) = x
variable {O: Set X} {φ: X → E n} {ψ: E n → X}
lemma Cell.pp (h: Cell O φ ψ) (w: Cochain X q): w - pull φ (pull ψ w) ∈ V O:=
  V_one h.op fun s hs => by
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrArg _ (funext fun t => (h.r _ (hs t)).symm)
lemma supp_closed (b: Cochain X q): IsClosed {x | ¬ Van b x}:=by
  obtain ⟨O,hO,h1,h2⟩:=V_open (c:=b)
  have: {x | ¬ Van b x} = Oᶜ:=by ext x; exact not_congr ⟨h2 x,h1 x⟩
  rw [this]; exact hO.isClosed_compl
lemma Cell.supp [CompactSpace X] (h: Cell O φ ψ) {b: Cochain X q} (hb: b ∈ V (univ \ O)):
    ∃ a ≥ 0,pull ψ b ∈ V (univ \ bx n a):=by
  have h1: IsCompact {x | ¬ Van b x}:=(supp_closed b).isCompact
  have h2: {x | ¬ Van b x} ⊆ O:=fun x hx => by by_contra h; exact hx (hb x ⟨trivial,h⟩)
  obtain ⟨C,hC⟩:=(h1.image_of_continuousOn (h.cφ.mono h2)).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,V_sub (V_pull (O:={x | Van b x}) (fun x hx => hx) isOpen_univ
    h.cψ.continuousOn) fun y hy => ⟨trivial,?_⟩⟩
  by_contra h3
  have h4:=hC _ ⟨ψ y,h3,rfl⟩
  rw [h.l] at h4
  exact hy.2 fun i => abs_le.1 (((norm_le_pi_norm y i).trans h4).trans (le_max_left _ _))
lemma Cell.push [CompactSpace X] (h: Cell O φ ψ) {z: Cochain X q} (hz: z ∈ Ex univ O q):
    ∃ a ≥ 0,pull ψ z ∈ Ex univ (bx n a) q:=by
  have h1: ∀ {q} {c: Cochain X q},c ∈ V univ → pull ψ c ∈ V univ:=fun hc =>
    V_sub (V_pull hc isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩
  cases q with
  | zero => exact ⟨0,le_rfl,h1 hz⟩
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨a,ha,h2⟩:=h.supp hb
    exact ⟨a,ha,mem_Ex.2 ⟨_,h2,h1 hb'⟩⟩
lemma Cell.back [CompactSpace X] [T2Space X] (h: Cell O φ ψ) {w: Cochain X q}
    (hw: w ∈ V (univ \ O)) {a: ℝ} (h1: pull ψ w ∈ Ex univ (bx n a) q): w ∈ Ex univ O q:=by
  have hc: IsCompact (bx n (a+1)):=by
    have: bx n (a+1) = univ.pi fun _ => Icc (-(a+1)) (a+1):=by
      ext x; exact ⟨fun h i _ => h i,fun h i => h i trivial⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h2: ψ '' bx n (a+1) ⊆ O:=by rintro _ ⟨y,-,rfl⟩; exact h.mem y
  have h3: IsClosed (ψ '' bx n (a+1)):=(hc.image h.cψ).isClosed
  have h4:=Ex_pull (O:=univ) (S:=bx n a) (O':=O) (S':=O ∩ φ ⁻¹' bx n a) h.op h.cφ
    (fun _ _ => trivial) (fun x hx => hx) h1
  have h5:=add_mem (V_le_Ex O (O ∩ φ ⁻¹' bx n a) q (h.pp w)) h4
  rw [sub_add_cancel] at h5
  refine Ex_mono (S:=O ∩ φ ⁻¹' bx n a) (fun x hx => hx.2.1) _
    (glob (A:=ψ '' bx n (a+1)) ?_ (h3.closure_eq.trans_subset h2) hw h5)
  have h6: IsOpen {y: E n | ∀ i,y i ∈ Ioo (-(a+1)) (a+1)}:=by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  refine (interior_maximal ?_ (h.cφ.isOpen_inter_preimage h.op h6)).trans' ?_
  · exact fun x hx => ⟨φ x,fun i => ⟨(hx.2 i).1.le,(hx.2 i).2.le⟩,h.r x hx.1⟩
  · exact fun x hx => ⟨hx.1,fun i => ⟨by linarith [(hx.2 i).1],by linarith [(hx.2 i).2]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def Pt (x: M) (w: Cochain M n): Prop:=w ∈ V (univ \ {x}) ∧ ∃ O',IsOpen O' ∧ x ∈ O' ∧
  w - Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n
lemma nhd [CompactSpace M] [T2Space M] {O: Set M} (hO: IsOpen O) {x: M} (hx: x ∈ O):
    ∃ A: Set M,{x} ⊆ interior A ∧ closure A ⊆ O:=by
  obtain ⟨A,h1,h2,h3⟩:=exists_mem_nhds_isClosed_subset (hO.mem_nhds hx)
  exact ⟨A,singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h1),h2.closure_eq.trans_subset h3⟩
lemma Pt.uniq [CompactSpace M] [T2Space M] {x: M} {w w': Cochain M n} (h: Pt x w)
    (h': Pt x w'): w - w' ∈ Ex univ {x} n:=by
  obtain ⟨h1,O,hO,hx,h2⟩:=h
  obtain ⟨h1',O',hO',hx',h2'⟩:=h'
  obtain ⟨A,hA,hA'⟩:=nhd (hO.inter hO') ⟨hx,hx'⟩
  refine glob hA hA' (V_sub (sub_mem h1 h1') fun y hy => ⟨trivial,fun h => hy.2 ?_⟩) ?_
  · rw [mem_singleton_iff.1 h]; exact ⟨hx,hx'⟩
  · have:=sub_mem (Ex_sub inter_subset_left _ h2) (Ex_sub inter_subset_right _ h2')
    rwa [sub_sub_sub_cancel_right] at this
lemma Pt.exists [CompactSpace M] [T2Space M] (x: M): ∃ w: Cochain M n,Pt x w:=by
  obtain ⟨A,hA,hA'⟩:=nhd (chartAt (E n) x).open_source (mem_chart_source _ x)
  let f: M → E n:=fun y => chartAt (E n) x y - chartAt (E n) x x
  have hf: ContinuousOn f (chartAt (E n) x).source:=
    (chartAt (E n) x).continuousOn.sub continuousOn_const
  refine ⟨cut A (Ω f),V_cut' (V_sub (V_Ω (chartAt (E n) x).open_source hf) fun y hy =>
    ⟨hA' hy.2,fun h => hy.1.2 ?_⟩),interior A,isOpen_interior,hA rfl,V_le_Ex _ _ _ ?_⟩
  · exact (chartAt (E n) x).injOn (hA' hy.2) (mem_chart_source _ x) (sub_eq_zero.1 h)
  · have:=neg_mem (V_cut_int A (Ω f))
    convert this using 1
    conv_lhs => rw [← cut_compl A (Ω f)]
    simp only [cut_compl]
    rw [← sub_eq_zero]
    have h1:=cut_compl A (Ω f)
    rw [sub_neg_eq_add,sub_add_eq_add_sub,h1,sub_self]
structure PA (n: ℕ) [ChartedSpace (E n) M] (O: Set M): Prop where
  top: ∀ q,n < q → Cy univ O q ≤ Ex univ O q
  span: Cy univ O n ≤ Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w}
  ex: ∃ lam: Cochain M n →ₗ[ℝ] ℝ,(∀ c ∈ Ex univ O n,lam c = 0) ∧
    ∀ x ∈ O,∀ w,Pt x w → lam w = 1
structure OCell (O: Set M) (φ: M → E n) (ψ: E n → M): Prop extends Cell O φ ψ where
  nrm: ∀ x ∈ O,∀ w,Pt x w → ∃ a,pull ψ w - Ω (fun y: E n => y) ∈ Ex univ (bx n a) n
variable [CompactSpace M] [T2Space M]
lemma OCell.span {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) {z: Cochain M n}
    (hz: z ∈ Cy univ O n) {x: M} (hx: x ∈ O) {w: Cochain M n} (hw: Pt x w):
    ∃ r: ℝ,z - r • w ∈ Ex univ O n:=by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n n a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  obtain ⟨a₂,h3⟩:=h.nrm x hx w hw
  refine ⟨r,h.back (a:=max a₁ a₂) (sub_mem hz.1 (Submodule.smul_mem _ _ (V_sub hw.1 fun y hy =>
    ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩))) ?_⟩
  have h4:=sub_mem (Ex_mono (S':=bx n (max a₁ a₂)) (fun x hx => bx_mono (le_max_left _ _) hx.2) _ h2)
    (Submodule.smul_mem _ r (Ex_mono (fun x hx => bx_mono (le_max_right _ _) hx.2) _ h3))
  convert h4 using 1
  rw [ωq_self,map_sub,map_smul,smul_sub]; abel
lemma OCell.ne {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) (hq: q ≠ n):
    Cy univ O q ≤ Ex univ O q:=fun z hz => by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n q a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  refine h.back (a:=a₁) hz.1 ?_
  simpa [ωq,hq.symm] using h2
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
lemma fac {C C': Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup C'] [Module ℝ C']
    (Z: Submodule ℝ C) (f: C →ₗ[ℝ] C') (ν: C →ₗ[ℝ] ℝ) (U: Submodule ℝ C')
    (h: ∀ z ∈ Z,f z ∈ U → ν z = 0):
    ∃ μ: C' →ₗ[ℝ] ℝ,(∀ u ∈ U,μ u = 0) ∧ ∀ z ∈ Z,μ (f z) = ν z:=by
  let g: Z →ₗ[ℝ] C' ⧸ U:=U.mkQ ∘ₗ f ∘ₗ Z.subtype
  obtain ⟨s,hs⟩:=g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨t,ht⟩:=(ν ∘ₗ Z.subtype ∘ₗ s).exists_extend
  refine ⟨t ∘ₗ U.mkQ,fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu],fun z hz => ?_⟩
  have h1: t (g ⟨z,hz⟩) = ν (s (g.rangeRestrict ⟨z,hz⟩)):=
    LinearMap.congr_fun ht (g.rangeRestrict ⟨z,hz⟩)
  have h2: g (s (g.rangeRestrict ⟨z,hz⟩)) = g ⟨z,hz⟩:=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict ⟨z,hz⟩))
  have h3:=h _ (sub_mem (s (g.rangeRestrict ⟨z,hz⟩)).2 hz) ((Submodule.Quotient.mk_eq_zero U).1 (by
    have:=sub_eq_zero.2 h2
    rw [← map_sub] at this; exact this))
  rw [map_sub,sub_eq_zero] at h3
  exact h1.trans h3
variable [TopologicalSpace X]
lemma part [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O₁ O₂: Set X} (h₁: IsOpen O₁)
    (h₂: IsOpen O₂): ∃ A: Set X,(O₁ ∪ O₂) ∩ closure A ⊆ O₁ ∧ (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂:=by
  letI:=TopologicalSpace.metrizableSpaceMetric X
  have key: ∀ {O₁ O₂: Set X},IsOpen O₂ → (O₁ ∪ O₂) ∩
      {x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ} ⊆ O₁:=by
    rintro O₁ O₂ h₂ x ⟨hx,h⟩
    by_contra h1
    have h3: Metric.infEDist x O₂ᶜ = 0:=le_antisymm
      (h.trans (Metric.infEDist_zero_of_mem h1).le) bot_le
    exact (Metric.mem_iff_infEDist_zero_of_closed h₂.isClosed_compl).2 h3 (hx.resolve_left h1)
  refine ⟨{x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ},?_,?_⟩
  · rw [(isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist).closure_eq]
    exact key h₂
  · refine Subset.trans (inter_subset_inter_right _ (closure_minimal (fun x hx => ?_)
      (isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist))) (union_comm O₂ O₁ ▸ key h₁)
    exact (not_le.1 (show ¬ Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ from hx)).le
variable {A O O₁ O₂: Set X}
lemma V_off (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) {z: Cochain X q} (hz: z ∈ V (univ \ (O₁ ∪ O₂))):
    cut A z ∈ V (univ \ O₁):=
  V_cut' (V_sub hz fun _ hx => ⟨trivial,fun h' => hx.1.2 (h ⟨h',hx.2⟩)⟩)
lemma Cy_open {c: Cochain X p}: c ∈ Cy O univ p ↔ δ c ∈ V O:=
  ⟨fun h => h.2,fun h => ⟨fun _ hx => absurd trivial hx.2,h⟩⟩
lemma V_nil {c: Cochain X p}: c ∈ V (O \ univ):=fun _ hx => absurd trivial hx.2
lemma V_cap {c: Cochain X p} (h1: c ∈ V (univ \ O₁)) (h2: c ∈ V (univ \ O₂)):
    c ∈ V (univ \ (O₁ ∩ O₂)):=
  V_sub (V_union h1 h2) fun x hx => by
    by_cases h: x ∈ O₁
    exacts [Or.inr ⟨trivial,fun h' => hx.2 ⟨h,h'⟩⟩,Or.inl ⟨trivial,h⟩]
lemma V_sup {c: Cochain X p} (h1: c ∈ V O) (h2: c ∈ V (univ \ O)): c ∈ V univ:=
  V_sub (V_union h1 h2) fun x _ => by by_cases h: x ∈ O <;> simp [h]
lemma Ex_open {c: Cochain X (p+1)}: c ∈ Ex O univ (p+1) ↔ ∃ b,c - δ b ∈ V O:=
  mem_Ex.trans ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,V_nil,h⟩⟩
lemma Ex_cy {c: Cochain X p} (h: c ∈ Ex O univ p): δ c ∈ V O:=(Ex_le_Cy _ _ _ h).2
lemma split (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) {z: Cochain X q}
    (hz: z ∈ Cy univ (O₁ ∪ O₂) q): δ (cut A z) ∈ Cy univ (O₁ ∩ O₂) (q+1) ∧
    (δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) →
      ∃ z₁ ∈ Cy univ O₁ q,∃ z₂ ∈ Cy univ O₂ q,z = z₁ + z₂):=by
  have h1:=V_off h hz.1
  have h2: cut Aᶜ z ∈ V (univ \ O₂):=V_off (by rwa [union_comm]) (by rw [union_comm]; exact hz.1)
  have h3: δ (cut A z) = δ z - δ (cut Aᶜ z):=by
    rw [← map_sub]; congr 1; exact eq_sub_of_add_eq (cut_compl A z)
  have hz2: δ z ∈ V univ:=hz.2
  refine ⟨⟨V_cap (V_δ h1) ?_,by change δ _ ∈ V univ; rw [δδ]; exact zero_mem _⟩,fun h4 => ?_⟩
  · rw [h3]; exact sub_mem (V_mono (subset_univ _) hz2) (V_δ h2)
  · obtain ⟨w,hw,hw'⟩:=mem_Ex.1 h4
    refine ⟨cut A z - w,⟨sub_mem h1 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.1⟩),?_⟩,
      cut Aᶜ z + w,⟨add_mem h2 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.2⟩),?_⟩,?_⟩
    · change δ _ ∈ V univ; rw [map_sub]; exact hw'
    · change δ _ ∈ V univ
      have:=sub_mem hz2 hw'
      rw [map_add]; convert this using 1; rw [h3]; abel
    · conv_lhs => rw [← cut_compl A z]
      abel
lemma glue0 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ V (O₁ ∩ O₂)): ∃ c,c - c₁ ∈ V O₁ ∧ c - c₂ ∈ V O₂:=by
  refine ⟨cut A c₁ + cut Aᶜ c₂,?_,?_⟩
  · have h1: cut Aᶜ (c₁ - c₂) ∈ V O₁:=V_cut' (V_sub hc fun x hx => ⟨hx.1,h' ⟨Or.inl hx.1,hx.2⟩⟩)
    have:=neg_mem h1
    convert this using 1
    nth_rw 2 [← cut_compl A c₁]
    rw [map_sub]; abel
  · have h1: cut A (c₁ - c₂) ∈ V O₂:=V_cut' (V_sub hc fun x hx => ⟨h ⟨Or.inr hx.1,hx.2⟩,hx.1⟩)
    convert h1 using 1
    nth_rw 2 [← cut_compl A c₂]
    rw [map_sub]; abel
lemma glue1 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ Ex (O₁ ∩ O₂) univ p):
    ∃ c,c - c₁ ∈ Ex O₁ univ p ∧ c - c₂ ∈ Ex O₂ univ p:=by
  cases p with
  | zero => exact glue0 h h' hc
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    obtain ⟨c,h1,h2⟩:=glue0 h h' (c₁:=c₁ - δ (cut Aᶜ b)) (c₂:=c₂ + δ (cut A b)) (by
      convert hb using 1
      nth_rw 3 [← cut_compl A b]
      rw [map_add]; abel)
    refine ⟨c,Ex_open.2 ⟨-cut Aᶜ b,?_⟩,Ex_open.2 ⟨cut A b,?_⟩⟩
    · convert h1 using 1; rw [map_neg]; abel
    · convert h2 using 1; abel
def Inj (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ c: Cochain X p,δ c ∈ V O →
  (∀ z ∈ Cy univ O q,lam (cu n c z) = 0) → c ∈ Ex O univ p
def Sur (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ μ: Cochain X q →ₗ[ℝ] ℝ,
  (∀ z ∈ Ex univ O q,μ z = 0) → ∃ c: Cochain X p,δ c ∈ V O ∧ ∀ z ∈ Cy univ O q,μ z = lam (cu n c z)
def DU (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X): Prop:=∀ p q,p + q = n → Inj lam O p q ∧ Sur lam O p q
section pairing
variable {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
include hl
lemma lam_V {c: Cochain X n} (h: c ∈ V univ): lam c = 0:=hl _ (V_le_Ex _ _ _ h)
lemma lam_l {c: Cochain X p} {z: Cochain X q} (hc: c ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = 0:=lam_V hl (V_sup (V_cul hc _) (V_cur _ hz))
lemma lam_congr {c c': Cochain X p} {z: Cochain X q} (hc: c - c' ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = lam (cu n c' z):=by
  have:=lam_l hl hc hz
  rwa [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
lemma lam_r {c: Cochain X p} {z z': Cochain X q} (hz: z - z' ∈ V univ):
    lam (cu n c z) = lam (cu n c z'):=by
  have:=lam_V hl (V_cur (n:=n) c hz)
  rwa [map_sub,map_sub,sub_eq_zero] at this
lemma stokes (hn: p + (q+1) = n) (a: Cochain X p) (b: Cochain X q):
    lam (cu n (δ a) b) = -(-1) ^ p * lam (cu n a (δ b)):=by
  obtain ⟨m,rfl⟩: ∃ m,n = m+1:=⟨p + q,by omega⟩
  have:=hl (δ (cu m a b)) (mem_Ex.2 ⟨cu m a b,V_nil,by simp⟩)
  rw [δ_cu (by omega),map_add,map_smul,smul_eq_mul] at this
  linarith
lemma lam_Exl (hn: p + q = n) {c: Cochain X p} {z: Cochain X q} (hc: c ∈ Ex O univ p)
    (hz: z ∈ Cy univ O q): lam (cu n c z) = 0:=by
  cases p with
  | zero => exact lam_l hl hc hz.1
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    rw [lam_congr hl hb hz.1,stokes hl (by omega),lam_V hl (V_cur _ hz.2),mul_zero]
theorem DU.union (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    (h1: DU lam O₁) (h2: DU lam O₂) (h12: DU lam (O₁ ∩ O₂))
    (ht: Cy univ (O₁ ∩ O₂) (n+1) ≤ Ex univ (O₁ ∩ O₂) (n+1)): DU lam (O₁ ∪ O₂):=by
  have s1: ∀ {q},Cy univ O₁ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩,hz.2⟩
  have s2: ∀ {q},Cy univ O₂ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩,hz.2⟩
  have s3: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₁ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.1⟩,hz.2⟩
  have s4: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₂ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.2⟩,hz.2⟩
  intro p q hn
  constructor
  · intro c hc hcz
    have e1:=(h1 p q hn).1 c (V_mono subset_union_left hc) fun z hz => hcz z (s1 hz)
    have e2:=(h2 p q hn).1 c (V_mono subset_union_right hc) fun z hz => hcz z (s2 hz)
    cases p with
    | zero => exact V_union e1 e2
    | succ p =>
      obtain ⟨b₁,hb₁⟩:=Ex_open.1 e1
      obtain ⟨b₂,hb₂⟩:=Ex_open.1 e2
      have hn': p + (q+1) = n:=by omega
      let F:=lam ∘ₗ cu (q:=q+1) n (b₁ - b₂)
      obtain ⟨F₁,hF₁,hF₂⟩:=fac (Ex univ O₂ (q+1)) LinearMap.id F (Ex univ O₁ (q+1))
        fun y hy2 hy1 => by
          obtain ⟨w₁,hw₁,hw₁'⟩:=mem_Ex.1 hy1
          obtain ⟨w₂,hw₂,hw₂'⟩:=mem_Ex.1 hy2
          have e3:=hcz (w₁ - w₂) ⟨sub_mem
            (V_sub hw₁ fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩)
            (V_sub hw₂ fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩),by
              change δ _ ∈ V univ
              have:=sub_mem hw₂' hw₁'
              convert this using 1; rw [map_sub,LinearMap.id_apply]; abel⟩
          rw [map_sub,map_sub,lam_congr hl hb₁ hw₁,lam_congr hl hb₂ hw₂,stokes hl hn',
            stokes hl hn',← lam_r hl hw₁',← lam_r hl hw₂',← mul_sub] at e3
          have e4:=(mul_eq_zero.1 e3).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
          simpa [F] using e4
      obtain ⟨a₁,ha₁,ha₁'⟩:=(h1 p (q+1) hn').2 F₁ hF₁
      obtain ⟨a₂,ha₂,ha₂'⟩:=(h2 p (q+1) hn').2 (F - F₁) fun z hz => by
        rw [LinearMap.sub_apply,sub_eq_zero]; exact (hF₂ z hz).symm
      have e5: δ (b₁ - b₂) ∈ V (O₁ ∩ O₂):=by
        have:=sub_mem (V_mono inter_subset_right hb₂) (V_mono inter_subset_left hb₁)
        convert this using 1; rw [map_sub]; abel
      obtain ⟨b,hb,hb'⟩:=glue1 h h' (c₁:=b₁ - a₁) (c₂:=b₂ + a₂) ((h12 p (q+1) hn').1 _ (by
          have:=sub_mem (sub_mem e5 (V_mono inter_subset_left ha₁)) (V_mono inter_subset_right ha₂)
          convert this using 1; simp only [map_sub,map_add]; abel) fun z hz => by
          have e6:=ha₁' z (s3 hz)
          have e7:=ha₂' z (s4 hz)
          simp only [F,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_add,
            LinearMap.add_apply] at e6 e7 ⊢
          linarith)
      refine Ex_open.2 ⟨b,V_union ?_ ?_⟩
      · have:=sub_mem (add_mem hb₁ (neg_mem ha₁ |> neg_mem)) (Ex_cy hb)
        convert this using 1; simp only [map_sub]; abel
      · have:=sub_mem (sub_mem hb₂ ha₂) (Ex_cy hb')
        convert this using 1; simp only [map_sub,map_add]; abel
  · intro μ hμ
    obtain ⟨c₁,hc₁,hc₁'⟩:=(h1 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inl hx.2) _ hz)
    obtain ⟨c₂,hc₂,hc₂'⟩:=(h2 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inr hx.2) _ hz)
    obtain ⟨c,hc,hc'⟩:=glue1 h h' (c₁:=c₁) (c₂:=c₂) ((h12 p q hn).1 _ (by
        rw [map_sub]
        exact sub_mem (V_mono inter_subset_left hc₁) (V_mono inter_subset_right hc₂)) fun z hz => by
        rw [map_sub,LinearMap.sub_apply,map_sub,← hc₁' z (s3 hz),← hc₂' z (s4 hz),sub_self])
    have hcO: δ c ∈ V (O₁ ∪ O₂):=V_union
      (by have:=add_mem (Ex_cy hc) hc₁; rwa [map_sub,sub_add_cancel] at this)
      (by have:=add_mem (Ex_cy hc') hc₂; rwa [map_sub,sub_add_cancel] at this)
    let ν:=μ - lam ∘ₗ cu (q:=q) n c
    have hν1: ∀ z ∈ Cy univ O₁ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₁' z hz,sub_self]
    have hν2: ∀ z ∈ Cy univ O₂ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc' hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₂' z hz,sub_self]
    have hν: ∀ z ∈ Cy univ (O₁ ∪ O₂) q,δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) → ν z = 0:=
      fun z hz hz' => by
        obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 hz'
        rw [map_add,hν1 _ hz₁,hν2 _ hz₂,add_zero]
    cases p with
    | zero =>
      obtain rfl: q = n:=by omega
      exact ⟨c,hcO,fun z hz => sub_eq_zero.1 (hν z hz (ht (split h h' hz).1))⟩
    | succ p =>
      have hn': p + (q+1) = n:=by omega
      obtain ⟨μ',hμ1,hμ2⟩:=fac _ (δ ∘ₗ cut A) ν _ hν
      obtain ⟨b,hb,hb'⟩:=(h12 p (q+1) hn').2 μ' hμ1
      obtain ⟨c₃,h3,h4⟩:=glue0 h h' (c₁:=δ (cut Aᶜ b)) (c₂:=-δ (cut A b)) (by
        convert hb using 1
        nth_rw 3 [← cut_compl A b]
        rw [map_add]; abel)
      have h5: δ c₃ ∈ V (O₁ ∪ O₂):=V_union (by simpa using V_δ h3) (by simpa using V_δ h4)
      refine ⟨c + (-(-1) ^ p: ℝ) • c₃,?_,fun z hz => ?_⟩
      · rw [map_add,map_smul]; exact add_mem hcO (Submodule.smul_mem _ _ h5)
      · have e1: lam (cu n c₃ z) = -(-1) ^ p * ν z:=by
          have e2: δ (cut Aᶜ z) - -δ (cut A z) ∈ V univ:=by
            have: δ z ∈ V univ:=hz.2
            convert this using 1
            nth_rw 3 [← cut_compl A z]
            rw [map_add]; abel
          rw [← hμ2 z hz,LinearMap.comp_apply,hb' _ (split h h' hz).1]
          nth_rw 1 [← cut_compl A z]
          rw [map_add,map_add,lam_congr hl h3 (V_off h hz.1),lam_congr hl h4 (V_off (by
            rwa [union_comm]) (by rw [union_comm]; exact hz.1)),stokes hl hn',map_neg,
            LinearMap.neg_apply,map_neg,stokes hl hn',lam_r hl e2,map_neg,map_neg]
          nth_rw 3 [← cut_compl A b]
          rw [map_add,LinearMap.add_apply,map_add]; ring
        have e3: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
        rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e1,
          smul_eq_mul]
        simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
        linear_combination (lam (cu n c z) - μ z) * e3
end pairing
end MO362233Germ
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O U W: Set X} {p q r: ℕ}
def piece (O: Set X) (n: ℕ): Submodule ℝ (Cochain X n):=
  Cy O univ n ⊓ (Ex O univ n).exists_isCompl.choose
lemma piece_split (O: Set X) (n: ℕ):
    ∃ f: Cochain X n →ₗ[ℝ] piece O n,∀ a,δ a ∈ V O → a - (f a).val ∈ Ex O univ n:=by
  have h:=(Ex O univ n).exists_isCompl.choose_spec.symm
  let F:=Submodule.projection _ _ h
  have hf (a: Cochain X n): a - F a ∈ Ex O univ n:=
    Submodule.sub_projection_mem h a
  let g: Cy O univ n →ₗ[ℝ] piece O n:=
    (F.comp (Cy O univ n).subtype).codRestrict _ fun a ↦
      ⟨by
        have eq:=sub_mem a.property (Ex_le_Cy _ _ _ (hf a.val))
        rwa [sub_sub_cancel] at eq,
      (Submodule.projectionOnto _ _ h a.val).property⟩
  obtain ⟨f,hg⟩:=g.exists_extend
  refine ⟨f,fun a ha ↦ ?_⟩
  have e: (f a).val = F a:=
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨a,Cy_open.mpr ha⟩)
  rw [e]
  exact hf a
def pick (O: Set X) (n: ℕ):=(piece_split O n).choose
lemma pick_sub {a: Cochain X p} (ha: δ a ∈ V O):
    a - (pick O p a).val ∈ Ex O univ p:=(piece_split O p).choose_spec _ ha
lemma pick_unique {a: piece O p} (ha: a.val ∈ Ex O univ p): a = 0:=
  Subtype.ext (Submodule.disjoint_def.mp
    (Ex O univ p).exists_isCompl.choose_spec.disjoint _ ha a.property.2)
lemma pick_id (a: piece O p): pick O p a.val = a:=
  (sub_eq_zero.mp (pick_unique (a:=a - pick O p a.val) (pick_sub a.property.1.2))).symm
def H (O: Set X):=DirectSum ℕ fun n ↦ ↥(piece O n)
instance (O: Set X): AddCommGroup (H O):=by unfold H; infer_instance
instance (O: Set X): Module ℝ (H O):=by unfold H; infer_instance
def cls (O: Set X) {n: ℕ}: Cochain X n →ₗ[ℝ] H O:=
  (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) n).comp (pick O n)
def op {B: Type} [AddCommGroup B] [Module ℝ B]
    (O: Set X) (f: ∀ n,Cochain X n →ₗ[ℝ] B): H O →ₗ[ℝ] B:=
  DirectSum.toModule ℝ ℕ B fun i ↦ (f i).comp (piece O i).subtype
lemma op_cls {B: Type} [AddCommGroup B] [Module ℝ B]
    (f: ∀ n,Cochain X n →ₗ[ℝ] B) {a: Cochain X p} (ha: δ a ∈ V O)
    (hf: ∀ b ∈ Ex O univ p,f p b = 0): op O f (cls O a) = f p a:=by
  have e:=hf _ (pick_sub ha)
  rw [map_sub,sub_eq_zero] at e
  erw [op,cls,LinearMap.comp_apply,DirectSum.toModule_lof]
  exact e.symm
lemma cls_zero {a: Cochain X p} (ha: a ∈ Ex O univ p): cls O a = 0:=by
  have e:=pick_unique (a:=pick O p a) (by
    have h:=sub_mem ha (pick_sub (Ex_cy ha))
    rwa [sub_sub_cancel] at h)
  erw [cls,LinearMap.comp_apply,e,map_zero]; rfl
lemma cls_zero_iff {a: Cochain X p} (ha: δ a ∈ V O):
    cls O a = 0 ↔ a ∈ Ex O univ p:=by
  refine ⟨fun he ↦ ?_,cls_zero⟩
  have h: pick O p a = 0:=by
    unfold cls at he
    change (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) p) (pick O p a) = 0 at he
    simpa using congrArg (fun z: DirectSum ℕ (fun i ↦ ↥(piece O i)) ↦ z p) he
  simpa [h] using pick_sub ha
lemma cls_eq {a b: Cochain X p} (hab: a - b ∈ Ex O univ p): cls O a = cls O b:=
  sub_eq_zero.mp (by simpa only [map_sub] using cls_zero hab)
lemma cls_ind {P: H O → Prop} (x: H O) (h0: P 0)
    (hp: ∀ {n} (a: Cochain X n),δ a ∈ V O → P (cls O a))
    (ha: ∀ x y,P x → P y → P (x+y)): P x:=by
  refine DirectSum.induction_on x h0 (fun i a ↦ ?_) ha
  have e:=hp a.val a.property.1.2
  erw [cls,LinearMap.comp_apply,pick_id] at e
  exact e
lemma op_at {B: Type} [AddCommGroup B] [Module ℝ B]
    (f: ∀ n,Cochain X n →ₗ[ℝ] B) (a: Cochain X p):
    op O f (cls O a) = f p (pick O p a).val:=by
  erw [op,cls,LinearMap.comp_apply,DirectSum.toModule_lof]; rfl
def cupH (O: Set X): H O →ₗ[ℝ] H O →ₗ[ℝ] H O:=
  op (B:=H O →ₗ[ℝ] H O) O fun p ↦ LinearMap.mk
    { toFun:=fun a ↦ op (B:=H O) O fun q ↦ (cls O).comp (cu (p+q) a)
      map_add':=by
        intro a b
        ext x: 1
        induction x using cls_ind with
        | h0 => simp
        | hp => simp [op_at]
        | ha x y hx hy => rw [map_add _ x y,map_add _ x y,hx,hy] }
    (by
      intro r a
      ext x: 1
      induction x using cls_ind with
      | h0 => simp
      | hp => simp [op_at]
      | ha x y hx hy => simp only [map_add,hx,hy])
lemma cu_cy (hr: r = p+q) {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O): δ (cu r a b) ∈ V O:=by
  rw [δ_cu hr]
  exact add_mem (V_cul ha _) (Submodule.smul_mem _ _ (V_cur _ hb))
lemma cupH_cls {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O):
    cupH O (cls O a) (cls O b) = cls O (cu (p+q) a b):=by
  unfold cupH
  rw [op_cls _ ha]
  · exact op_cls (fun q ↦ (cls O).comp (cu (p+q) a)) hb fun z hz ↦
      cls_zero (cu_Ex_r rfl hz ha fun _ hx ↦ .inr ⟨hx,id⟩)
  intro z hz
  apply LinearMap.ext
  intro x
  induction x using cls_ind with
  | h0 => simp
  | @hp q b hb =>
    change op O (fun q ↦ (cls O).comp (cu (p+q) z)) (cls O b) = 0
    rw [op_cls _ hb]
    · exact cls_zero (cu_Ex_l rfl hz hb fun _ hx ↦ .inr ⟨hx,id⟩)
    · exact fun v hv ↦ cls_zero (cu_Ex_r rfl hv (Ex_cy hz) fun _ hx ↦ .inr ⟨hx,id⟩)
  | ha x y hx hy => rw [map_add,hx,hy]; simp
instance (O: Set X): Mul (H O):=⟨fun a b ↦ cupH O a b⟩
instance (O: Set X): One (H O):=⟨cls O one⟩
lemma cls_mul (hr: r = p+q) {a: Cochain X p} {b: Cochain X q}
    (ha: δ a ∈ V O) (hb: δ b ∈ V O):
    cls O a * cls O b = cls O (cu r a b):=by subst r; exact cupH_cls ha hb
lemma one_cy: δ (one: Cochain X 0) ∈ V O:=by rw [δ_one]; exact zero_mem _
instance (O: Set X): Ring (H O) where
  left_distrib a b c:=map_add (cupH O a) b c
  right_distrib a b c:=by change cupH O (a+b) c = _; rw [map_add]; rfl
  zero_mul x:=by change cupH O 0 x = _; rw [map_zero]; rfl
  mul_zero x:=map_zero (cupH O x)
  one_mul x:=by
    change cupH O (cls O one) x = x
    induction x using cls_ind with
    | h0 => rw [map_zero]
    | hp a ha => change cls O one * cls O a = _; rw [cls_mul (zero_add _).symm one_cy ha,cu_one]
    | ha x y hx hy => rw [map_add,hx,hy]
  mul_one x:=by
    change cupH O x (cls O one) = x
    induction x using cls_ind with
    | h0 => rw [map_zero]; rfl
    | hp a ha => rw [cupH_cls ha one_cy]; exact congrArg (cls O) (one_cu a)
    | ha x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy]
  mul_assoc x y z:=by
    change cupH O (cupH O x y) z = cupH O x (cupH O y z)
    induction x using cls_ind with
    | h0 => simp
    | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | @hp p a ha =>
      induction y using cls_ind with
      | h0 => simp
      | ha x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
      | @hp q b hb =>
        induction z using cls_ind with
        | h0 => simp
        | ha x y hx hy => simp only [map_add,hx,hy]
        | @hp r c hc =>
          rw [cupH_cls ha hb,cupH_cls hb hc,cupH_cls (cu_cy rfl ha hb) hc,
            show cupH O (cls O a) (cls O (cu (q+r) b c)) =
              cls O (cu (p+q+r) a (cu (q+r) b c)) from
                cls_mul (by omega) ha (cu_cy rfl hb hc),
            cu_assoc _ _ _ rfl rfl rfl]
instance (O: Set X): Algebra ℝ (H O):=
  Algebra.ofModule (fun r x y ↦ by change cupH O (r • x) y = _; rw [map_smul]; rfl)
    fun _ x _ ↦ map_smul (cupH O x) _ _
def pureH (n: ℕ) (x: H O):=∃ a: Cochain X n,δ a ∈ V O ∧ cls O a = x
lemma pureH.mul {x y: H O} (hx: pureH p x) (hy: pureH q y) (hr: r = p+q):
    pureH r (x*y):=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  exact ⟨_,cu_cy hr ha hb,(cls_mul hr ha hb).symm⟩
lemma pureH.add {x y: H O} (hx: pureH p x) (hy: pureH p y): pureH p (x+y):=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  exact ⟨a+b,by rw [map_add]; exact add_mem ha hb,map_add _ _ _⟩
lemma pureH.smul {x: H O} (hx: pureH p x) (r: ℝ): pureH p (r • x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨r • a,by rw [map_smul]; exact Submodule.smul_mem _ r ha,map_smul _ _ _⟩
end MO362233Gauss
end
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] {O: ℕ → Set X}
lemma glueN (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (c: ℕ → Cochain X p): ∃ c',∀ i,c' - c i ∈ V (O i):=by
  classical
  refine ⟨fun s => if h: ∃ i,s (vtx 0) ∈ O i then c h.choose s else 0,fun i =>
    V_one (hO i) fun s hs => ?_⟩
  have h: ∃ i,s (vtx 0) ∈ O i:=⟨i,hs _⟩
  have h1: h.choose = i:=by
    by_contra h2
    exact (hd h2).le_bot ⟨h.choose_spec,hs _⟩
  rw [Pi.sub_apply,sub_eq_zero]
  simp only [dif_pos h,h1]
lemma cutO (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ V (univ \ ⋃ i,O i)):
    cut (O i) z ∈ V (univ \ O i) ∧ z - cut (O i) z ∈ V (O i) ∧
      δ (cut (O i) z) - cut (O i) (δ z) ∈ V univ:=by
  have h1: ∀ {q} {z: Cochain X q},z ∈ V (univ \ ⋃ i,O i) → cut (O i) z ∈ V (univ \ O i):=
    fun hz => V_cut' (V_sub hz fun x hx => ⟨trivial,fun h => by
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      have hij: j ≠ i:=by rintro rfl; exact hx.1.2 hj
      exact (((hd hij).closure_right (hO j)).le_bot ⟨hj,hx.2⟩)⟩)
  have h2: ∀ {q} (z: Cochain X q),z - cut (O i) z ∈ V (O i):=fun z => by
    have:=V_cut_int (O i) z
    rw [(hO i).interior_eq] at this
    convert this using 1
    exact sub_eq_of_eq_add' (cut_compl _ z).symm
  refine ⟨h1 hz,h2 z,V_sup (O:=O i) ?_ (sub_mem (V_δ (h1 hz)) (h1 (V_δ hz)))⟩
  have:=sub_mem (h2 (δ z)) (V_δ (h2 z))
  convert this using 1; rw [map_sub]; abel
lemma cut_Cy (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Cy univ (⋃ i,O i) q): cut (O i) z ∈ Cy univ (O i) q:=by
  obtain ⟨h1,-,h3⟩:=cutO hO hd i hz.1
  refine ⟨h1,?_⟩
  have:=add_mem h3 (V_cut (O i) hz.2)
  rw [sub_add_cancel] at this; exact this
lemma cut_Ex (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Ex univ (⋃ i,O i) q): cut (O i) z ∈ Ex univ (O i) q:=by
  cases q with
  | zero => exact V_cut _ hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨h1,-,h3⟩:=cutO hO hd i hb
    refine mem_Ex.2 ⟨_,h1,?_⟩
    have:=sub_mem (V_cut (O i) hb') h3
    convert this using 1; rw [map_sub]; abel
lemma fin_sum [CompactSpace X] (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) {z: Cochain X q}
    (hz: z ∈ V (univ \ ⋃ i,O i)): ∃ F: Finset ℕ,z - ∑ i ∈ F,cut (O i) z ∈ V univ ∧
      ∀ i ∉ F,cut (O i) z ∈ V univ:=by
  classical
  obtain ⟨F,hF⟩:=(supp_closed z).isCompact.elim_finite_subcover O hO fun x hx => by
    by_contra h; exact hx (hz x ⟨trivial,h⟩)
  have h1: ∀ x ∉ ⋃ i ∈ F,O i,Van z x:=fun x hx => by
    by_contra h; exact hx (hF h)
  have h2: ∀ i ∉ F,cut (O i) z ∈ V univ:=fun i hi =>
    V_sup (V_cut _ fun x hx => h1 x fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨j,hj,hxj⟩:=h
      exact (hd (show j ≠ i by rintro rfl; exact hi hj)).le_bot ⟨hxj,hx⟩) (cutO hO hd i hz).1
  refine ⟨F,fun x _ => ?_,h2⟩
  by_cases hx: x ∈ ⋃ i ∈ F,O i
  · simp only [mem_iUnion] at hx
    obtain ⟨j,hj,hxj⟩:=hx
    refine V_mono (singleton_subset_iff.2 hxj) ?_ x rfl
    rw [← Finset.add_sum_erase _ _ hj,← sub_sub]
    refine sub_mem (cutO hO hd j hz).2.1 (sum_mem fun i hi => V_sub (cutO hO hd i hz).1
      fun y hy => ⟨trivial,fun h => (hd (Finset.ne_of_mem_erase hi)).le_bot ⟨h,hy⟩⟩)
  · refine V_pt.1 (sub_mem (V_pt.2 (h1 x hx)) (sum_mem fun i _ => V_cut _ (V_pt.2 (h1 x hx))))
theorem DU.disj [CompactSpace X] {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
    (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (h: ∀ i,DU lam (O i)): DU lam (⋃ i,O i):=by
  have hV: ∀ {q} {c: Cochain X q},(∀ i,c ∈ V (O i)) → c ∈ V (⋃ i,O i):=fun h x hx => by
    obtain ⟨i,hi⟩:=mem_iUnion.1 hx; exact h i x hi
  have hm: ∀ i,O i ⊆ ⋃ i,O i:=fun i => subset_iUnion O i
  intro p q hn
  constructor
  · intro c hc hcz
    have h1:=fun i => (h i p q hn).1 c (V_mono (hm i) hc) fun z hz => hcz z
      ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (hm i h)⟩,hz.2⟩
    cases p with
    | zero => exact hV h1
    | succ p =>
      choose b hb using fun i => Ex_open.1 (h1 i)
      obtain ⟨b',hb'⟩:=glueN hO hd b
      refine Ex_open.2 ⟨b',hV fun i => ?_⟩
      have:=sub_mem (hb i) (V_δ (hb' i))
      convert this using 1; rw [map_sub]; abel
  · intro μ hμ
    choose c hc hc' using fun i => (h i p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => hm i hx.2) _ hz)
    obtain ⟨c',h1⟩:=glueN hO hd c
    refine ⟨c',hV fun i => ?_,fun z hz => ?_⟩
    · have:=add_mem (V_δ (h1 i)) (hc i)
      rwa [map_sub,sub_add_cancel] at this
    · obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
      have h2:=hμ _ (V_le_Ex _ _ _ hF)
      rw [map_sub,sub_eq_zero,map_sum] at h2
      rw [h2,lam_r hl hF,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3:=cut_Cy hO hd i hz
      rw [hc' i _ h3,lam_congr hl (h1 i) h3.1]
lemma DU.empty {lam: Cochain X n →ₗ[ℝ] ℝ}: DU lam (∅: Set X):=fun p q _ =>
  ⟨fun c _ _ => V_le_Ex _ _ _ fun _ h => h.elim,fun μ hμ => ⟨0,fun _ h => h.elim,fun z hz => by
    rw [hμ z (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)),map_zero,
      LinearMap.zero_apply,map_zero]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] [T2Space M]
lemma Pt.cy {x: M} {w: Cochain M n} (h: Pt x w) {O: Set M} (hx: x ∈ O): w ∈ Cy univ O n:=by
  obtain ⟨h1,O',hO',hx',h2⟩:=h
  refine ⟨V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩,?_⟩
  have h3: δ w ∈ V O':=by
    have:=(Ex_le_Cy _ _ _ h2).2
    change δ _ ∈ V O' at this
    rwa [map_sub,δ_ω,sub_zero] at this
  exact V_sup h3 (V_δ (V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by
    rw [mem_singleton_iff.1 h]; exact hx')⟩))
lemma PA.empty: PA n (∅: Set M) where
  top q _ z hz:=V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)
  span z hz:=Submodule.mem_sup_left (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩))
  ex:=⟨0,fun _ _ => rfl,fun _ h => h.elim⟩
lemma span_mono {O O': Set M} (h: O ⊆ O'):
    Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w} ≤
      Ex univ O' n ⊔ Submodule.span ℝ {w | ∃ x ∈ O',Pt x w}:=
  sup_le_sup (Ex_mono (fun _ hx => h hx.2) _)
    (Submodule.span_mono fun _ ⟨x,hx,hw⟩ => ⟨x,h hx,hw⟩)
theorem PA.union {A O₁ O₂: Set M} (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁)
    (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) (h1: PA n O₁) (h2: PA n O₂) (h12: PA n (O₁ ∩ O₂)):
    PA n (O₁ ∪ O₂) where
  top q hq z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (Ex_mono (fun x hx => Or.inl hx.2) _ (h1.top q hq hz₁))
      (Ex_mono (fun x hx => Or.inr hx.2) _ (h2.top q hq hz₂))
  span z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (span_mono subset_union_left (h1.span hz₁))
      (span_mono subset_union_right (h2.span hz₂))
  ex:=by
    obtain ⟨l₁,h3,h4⟩:=h1.ex
    obtain ⟨l₂,h5,h6⟩:=h2.ex
    obtain ⟨l,h7,h8⟩:=fac (Cy univ O₂ n) LinearMap.id (l₂ - l₁) (Cy univ O₁ n) fun z hz2 hz1 => by
      obtain ⟨e,he,w,hw,rfl⟩:=Submodule.mem_sup.1 (h12.span ⟨V_cap hz1.1 hz2.1,hz1.2⟩)
      have h9: ∀ w ∈ Submodule.span ℝ {w | ∃ x ∈ O₁ ∩ O₂,Pt x w},(l₂ - l₁) w = 0:=fun w hw => by
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨x,hx,hw⟩:=hw
          rw [LinearMap.sub_apply,h4 x hx.1 w hw,h6 x hx.2 w hw,sub_self]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
        | smul a x _ hx => rw [map_smul,hx,smul_zero]
      rw [map_add,h9 w hw,LinearMap.sub_apply,h3 e (Ex_mono (fun x hx => hx.2.1) _ he),
        h5 e (Ex_mono (fun x hx => hx.2.2) _ he),sub_self,add_zero]
    have e1: ∀ z ∈ Cy univ O₁ n,(l₁ + l) z = l₁ z:=fun z hz => by
      rw [LinearMap.add_apply,h7 z hz,add_zero]
    have e2: ∀ z ∈ Cy univ O₂ n,(l₁ + l) z = l₂ z:=fun z hz => by
      have:=h8 z hz
      rw [LinearMap.id_apply,LinearMap.sub_apply] at this
      rw [LinearMap.add_apply,this]; ring
    refine ⟨l₁ + l,fun c hc => ?_,fun x hx w hw => ?_⟩
    · have e3: ∀ {c},c ∈ V univ → (l₁ + l) c = 0:=fun hc => by
        have:=V_le_Ex univ O₁ n hc
        rw [e1 _ (Ex_le_Cy _ _ _ this),h3 _ this]
      cases n with
      | zero => exact e3 hc
      | succ n =>
        obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
        have e4: δ (cut A b) ∈ Ex univ O₁ (n+1):=mem_Ex.2 ⟨_,V_off h hb,by simp⟩
        have e5: δ (cut Aᶜ b) ∈ Ex univ O₂ (n+1):=mem_Ex.2 ⟨_,V_off (by rwa [union_comm])
          (by rw [union_comm]; exact hb),by simp⟩
        rw [← sub_add_cancel c (δ b),map_add,e3 hb']
        nth_rw 1 [← cut_compl A b]
        rw [map_add,map_add,e1 _ (Ex_le_Cy _ _ _ e4),e2 _ (Ex_le_Cy _ _ _ e5),h3 _ e4,h5 _ e5]
        simp
    · rcases hx with hx | hx
      · rw [e1 w (hw.cy hx),h4 x hx w hw]
      · rw [e2 w (hw.cy hx),h6 x hx w hw]
theorem PA.disj {O: ℕ → Set M} (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) (h: ∀ i,PA n (O i)): PA n (⋃ i,O i) where
  top q hq z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (V_le_Ex _ _ _ hF) (sum_mem fun i _ =>
      Ex_mono (fun x hx => subset_iUnion O i hx.2) _ ((h i).top q hq (cut_Cy hO hd i hz)))
  span z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (Submodule.mem_sup_left (V_le_Ex _ _ _ hF)) (sum_mem fun i _ =>
      span_mono (subset_iUnion O i) ((h i).span (cut_Cy hO hd i hz)))
  ex:=by
    choose l h1 h2 using fun i => (h i).ex
    have hV: ∀ i,∀ c ∈ V univ,l i c = 0:=fun i c hc => h1 i c (V_le_Ex _ _ _ hc)
    have hf: ∀ z ∈ Cy univ (⋃ i,O i) n,(Function.support fun i => l i (cut (O i) z)).Finite:=
      fun z hz => by
        obtain ⟨F,-,hF⟩:=fin_sum hO hd hz.1
        refine F.finite_toSet.subset fun i hi => ?_
        by_contra h; exact hi (hV i _ (hF i h))
    let g: Cy univ (⋃ i,O i) n →ₗ[ℝ] ℝ:=
      { toFun:=fun z => ∑ᶠ i,l i (cut (O i) z.1)
        map_add':=fun a b => by
          rw [← finsum_add_distrib (hf a.1 a.2) (hf b.1 b.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_add,map_add,map_add]
        map_smul':=fun r a => by
          rw [RingHom.id_apply,smul_finsum' _ (hf a.1 a.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_smul,map_smul,map_smul] }
    obtain ⟨lam,hlam⟩:=g.exists_extend
    have h3: ∀ z (hz: z ∈ Cy univ (⋃ i,O i) n),lam z = ∑ᶠ i,l i (cut (O i) z):=fun z hz =>
      LinearMap.congr_fun hlam ⟨z,hz⟩
    refine ⟨lam,fun c hc => ?_,fun x hx w hw => ?_⟩
    · rw [h3 c (Ex_le_Cy _ _ _ hc)]
      exact finsum_eq_zero_of_forall_eq_zero fun i => h1 i _ (cut_Ex hO hd i hc)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hx
      have h4:=cutO hO hd i (hw.cy hx).1
      rw [h3 w (hw.cy hx),finsum_eq_single _ i]
      · have h5:=hV i _ (V_sup h4.2.1 (sub_mem (hw.cy hi).1 h4.1))
        rw [map_sub,sub_eq_zero] at h5
        rw [← h5]; exact h2 i x hi w hw
      · intro j hj
        refine hV j _ (V_sup (O:=O j) (V_cut _ (V_sub hw.1 fun y hy => ⟨trivial,fun h => ?_⟩))
          (cutO hO hd j (hw.cy hx).1).1)
        rw [mem_singleton_iff.1 h] at hy
        exact (hd hj).le_bot ⟨hy,hi⟩
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X: Type} {p q m n k: ℕ}
def uns (L: List (Set X)): Set X:=L.foldr (· ∪ ·) ∅
lemma uns_append (L L': List (Set X)): uns (L ++ L') = uns L ∪ uns L':=by
  induction L with
  | nil => simp [uns]
  | cons B L ih => change B ∪ uns (L ++ L') = B ∪ uns L ∪ uns L'; rw [ih,union_assoc]
lemma uns_map (B: Set X) (L: List (Set X)): uns (L.map (B ∩ ·)) = B ∩ uns L:=by
  induction L with
  | nil => simp [uns]
  | cons C L ih => change B ∩ C ∪ uns (L.map (B ∩ ·)) = B ∩ (C ∪ uns L); rw [ih,inter_union_distrib_left]
section
variable [TopologicalSpace X] (𝓑: Set (Set X)) (P: Set X → Prop)
structure Br: Prop where
  op: ∀ B ∈ 𝓑,IsOpen B
  i: ∀ B ∈ 𝓑,∀ B' ∈ 𝓑,B ∩ B' ∈ 𝓑
  e: P ∅
  b: ∀ B ∈ 𝓑,P B
  u: ∀ O₁ O₂,IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂)
  d: ∀ O: ℕ → Set X,(∀ i,IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
    (∀ i,P (O i)) → P (⋃ i,O i)
variable {𝓑 P} (h: Br 𝓑 P)
include h
lemma Br.un_op {L: List (Set X)} (hL: ∀ B ∈ L,B ∈ 𝓑): IsOpen (uns L):=by
  induction L with
  | nil => exact isOpen_empty
  | cons B L ih => exact (h.op B (hL B (by simp))).union (ih fun B hB => hL B (by simp [hB]))
lemma Br.un: ∀ (m: ℕ) (L: List (Set X)),L.length = m → (∀ B ∈ L,B ∈ 𝓑) → P (uns L):=by
  intro m
  induction m with
  | zero => intro L hL _; rw [List.length_eq_zero_iff.1 hL]; exact h.e
  | succ m ih =>
    intro L hL hB
    obtain ⟨B,L,rfl⟩:=List.exists_cons_of_length_eq_add_one hL
    have h1: ∀ C ∈ L,C ∈ 𝓑:=fun C hC => hB C (by simp [hC])
    have h2: L.length = m:=by simpa using hL
    have h3: B ∈ 𝓑:=hB B (by simp)
    refine h.u B (uns L) (h.op B h3) (h.un_op h1) (h.b B h3) (ih L h2 h1) ?_
    rw [← uns_map]
    refine ih _ (by simpa using h2) fun C hC => ?_
    obtain ⟨C',hC',rfl⟩:=List.mem_map.1 hC
    exact h.i _ h3 _ (h1 C' hC')
lemma Br.un_inter {L L': List (Set X)} (hL: ∀ B ∈ L,B ∈ 𝓑) (hL': ∀ B ∈ L',B ∈ 𝓑):
    ∃ L'',(∀ B ∈ L'',B ∈ 𝓑) ∧ uns L'' = uns L ∩ uns L':=by
  induction L with
  | nil => exact ⟨[],by simp,by simp [uns]⟩
  | cons B L ih =>
    obtain ⟨L₁,h1,h2⟩:=ih fun C hC => hL C (by simp [hC])
    refine ⟨L'.map (B ∩ ·) ++ L₁,fun C hC => ?_,?_⟩
    · rcases List.mem_append.1 hC with hC | hC
      · obtain ⟨C',hC',rfl⟩:=List.mem_map.1 hC
        exact h.i _ (hL B (by simp)) _ (hL' C' hC')
      · exact h1 C hC
    · rw [uns_append,uns_map,h2]; exact (union_inter_distrib_right _ _ _).symm
theorem Br.local [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X} (hO: IsOpen O)
    (hb: ∀ O' ⊆ O,IsOpen O' → ∀ x ∈ O',∃ B ∈ 𝓑,x ∈ B ∧ B ⊆ O'): P O:=by
  classical
  letI:=TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨K,hK0,hKc,hKi,hKO⟩: ∃ K: ℕ → Set X,K 0 = ∅ ∧ (∀ i,IsCompact (K i)) ∧
      (∀ i,K i ⊆ interior (K (i+1))) ∧ ⋃ i,K i = O:=by
    let f: X → ENNReal:=fun x => Metric.infEDist x Oᶜ
    have hf: Continuous f:=Metric.continuous_infEDist
    refine ⟨fun i => match i with | 0 => ∅ | i+1 => {x | ((i+1: ℕ): ENNReal)⁻¹ ≤ f x},rfl,
      fun i => ?_,fun i => ?_,?_⟩
    · cases i with
      | zero => exact isCompact_empty
      | succ i => exact (isClosed_le continuous_const hf).isCompact
    · cases i with
      | zero => exact empty_subset _
      | succ i =>
        refine Subset.trans (fun x (hx: _ ≤ f x) => ?_) (interior_maximal (t:={x |
          ((i+1 + 1: ℕ): ENNReal)⁻¹ < f x}) (fun x (hx: _ < f x) => (le_of_lt hx: _ ≤ f x))
          (isOpen_lt continuous_const hf))
        exact lt_of_lt_of_le (ENNReal.inv_lt_inv.2 (by exact_mod_cast Nat.lt_succ_self _)) hx
    · ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        cases i with
        | zero => exact hi.elim
        | succ i =>
          by_contra hx
          have h1: f x = 0:=Metric.infEDist_zero_of_mem hx
          have h2: ((i+1: ℕ): ENNReal)⁻¹ ≤ f x:=hi
          rw [h1,nonpos_iff_eq_zero,ENNReal.inv_eq_zero] at h2
          exact ENNReal.natCast_ne_top _ h2
      · intro hx
        have h1: f x ≠ 0:=fun h1 =>
          ((Metric.mem_iff_infEDist_zero_of_closed hO.isClosed_compl).2 h1) hx
        obtain ⟨i,hi⟩:=ENNReal.exists_inv_nat_lt h1
        exact ⟨i+1,le_trans (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ i)) hi.le⟩
  have hKm: Monotone K:=monotone_nat_of_le_succ fun i => (hKi i).trans interior_subset
  let N: ℕ → Set X:=fun i => interior (K (i + 2)) \ K (i - 1)
  have hN: ∀ i,IsOpen (N i):=fun i => isOpen_interior.sdiff (hKc _).isClosed
  have hNO: ∀ i,N i ⊆ O:=fun i x hx => hKO ▸ mem_iUnion.2 ⟨_,interior_subset hx.1⟩
  have hNd: ∀ i j,i + 3 ≤ j → Disjoint (N i) (N j):=fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hx'.2 (hKm (by omega) (interior_subset hx.1))
  have hU: ∀ i,∃ L: List (Set X),(∀ B ∈ L,B ∈ 𝓑) ∧ K (i+1) \ interior (K i) ⊆ uns L ∧
      uns L ⊆ N i:=by
    intro i
    have h1: IsCompact (K (i+1) \ interior (K i)):=(hKc _).diff isOpen_interior
    refine h1.induction_on (p:=fun S => ∃ L: List (Set X),(∀ B ∈ L,B ∈ 𝓑) ∧ S ⊆ uns L ∧ uns L ⊆ N i)
      ⟨[],by simp,by simp,by simp [uns]⟩ (fun S T hST ⟨L,h1,h2,h3⟩ => ⟨L,h1,hST.trans h2,h3⟩)
      (fun S T ⟨L,h1,h2,h3⟩ ⟨L',h1',h2',h3'⟩ => ⟨L ++ L',fun B hB =>
        (List.mem_append.1 hB).elim (h1 B) (h1' B),by
          rw [uns_append]; exact union_subset_union h2 h2',by
          rw [uns_append]; exact union_subset h3 h3'⟩) fun x hx => ?_
    obtain ⟨B,hB,hxB,hBN⟩:=hb (N i) (hNO i) (hN i) x ⟨hKi _ hx.1,fun h2 => by
      cases i with
      | zero => rw [Nat.zero_sub,hK0] at h2; exact h2
      | succ i => exact hx.2 (hKi i h2)⟩
    exact ⟨B,mem_nhdsWithin_of_mem_nhds ((h.op B hB).mem_nhds hxB),[B],by simpa using hB,
      by simp [uns],by simpa [uns] using hBN⟩
  choose L hL1 hL2 hL3 using hU
  have hUo: ∀ i,IsOpen (uns (L i)):=fun i => h.un_op (hL1 i)
  have hfin: ∀ (J: ℕ → Prop) (m: ℕ),∃ L': List (Set X),(∀ B ∈ L',B ∈ 𝓑) ∧
      uns L' = ⋃ j,⋃ (_: J j ∧ j < m),uns (L j):=by
    intro J m
    induction m with
    | zero => exact ⟨[],by simp,by simp [uns]⟩
    | succ m ih =>
      obtain ⟨L',h1,h2⟩:=ih
      by_cases hJ: J m
      · refine ⟨L m ++ L',fun B hB => (List.mem_append.1 hB).elim (hL1 m B) (h1 B),?_⟩
        rw [uns_append,h2]
        ext x
        simp only [mem_union,mem_iUnion,exists_prop]
        constructor
        · rintro (hx | ⟨j,hj,hx⟩)
          exacts [⟨m,⟨hJ,by omega⟩,hx⟩,⟨j,⟨hj.1,by omega⟩,hx⟩]
        · rintro ⟨j,hj,hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj.2 with h | rfl
          exacts [Or.inr ⟨j,⟨hj.1,h⟩,hx⟩,Or.inl hx]
      · refine ⟨L',h1,h2.trans ?_⟩
        ext x
        simp only [mem_iUnion,exists_prop]
        refine exists_congr fun j => and_congr_left fun _ => and_congr_right fun hj => ?_
        have: j ≠ m:=by rintro rfl; exact hJ hj
        omega
  let Z: (ℕ → Prop) → Set X:=fun J => ⋃ j,⋃ (_: J j),uns (L j)
  have hZo: ∀ J,IsOpen (Z J):=fun J => isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j
  have key: ∀ (r: ℕ) (J: ℕ → Prop),P (Z (fun j => j % 3 = r % 3) ∩ Z J):=by
    intro r J
    have h1: Z (fun j => j % 3 = r % 3) ∩ Z J = ⋃ k,uns (L (3 * k + r % 3)) ∩ Z J:=by
      rw [← iUnion_inter]
      congr 1
      ext x
      simp only [Z,mem_iUnion,exists_prop]
      constructor
      · rintro ⟨j,hj,hx⟩
        exact ⟨j / 3,by rwa [show 3 * (j / 3) + r % 3 = j by omega]⟩
      · rintro ⟨k,hx⟩; exact ⟨_,by omega,hx⟩
    rw [h1]
    refine h.d _ (fun k => (hUo _).inter (hZo J)) (fun i j hij => ?_) fun k => ?_
    · refine Disjoint.mono (inter_subset_left.trans (hL3 _)) (inter_subset_left.trans (hL3 _)) ?_
      rcases lt_or_gt_of_ne hij with h | h
      exacts [hNd _ _ (by omega),(hNd _ _ (by omega)).symm]
    · obtain ⟨L',h2,h3⟩:=hfin J (3 * k + r % 3 + 3)
      obtain ⟨L'',h4,h5⟩:=h.un_inter (hL1 (3 * k + r % 3)) h2
      have h6: uns (L (3 * k + r % 3)) ∩ Z J = uns L'':=by
        rw [h5,h3]
        ext x
        simp only [Z,mem_inter_iff,mem_iUnion,exists_prop]
        refine and_congr_right fun hx => exists_congr fun j => ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h =>
          ⟨h.1.1,h.2⟩⟩
        by_contra h7
        exact (hNd _ _ (not_lt.1 h7)).le_bot ⟨hL3 _ hx,hL3 _ h.2⟩
      rw [h6]; exact h.un _ L'' rfl h4
  have key': ∀ r,P (Z fun j => j % 3 = r % 3):=fun r => by
    have:=key r (fun j => j % 3 = r % 3); rwa [inter_self] at this
  have h2:=h.u _ _ (hZo _) (hZo _) (key' 0) (key' 1) (key 0 _)
  have h3:=h.u _ _ ((hZo _).union (hZo _)) (hZo _) h2 (key' 2) (by
    have:=key 2 (fun j => j % 3 ≠ 2)
    convert this using 1
    rw [inter_comm]
    congr 1
    ext x
    simp only [Z,mem_union,mem_iUnion,exists_prop]
    constructor
    · rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩) <;> exact ⟨j,by omega,hx⟩
    · rintro ⟨j,hj,hx⟩
      rcases (by omega: j % 3 = 0 % 3 ∨ j % 3 = 1 % 3) with h | h
      exacts [Or.inl ⟨j,h,hx⟩,Or.inr ⟨j,h,hx⟩])
  convert h3 using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have h4: ∃ i,x ∈ K i:=by rw [← hKO] at hx; exact mem_iUnion.1 hx
    have h5:=Nat.find_spec h4
    have h6: ∃ j,x ∈ uns (L j):=by
      cases h7: Nat.find h4 with
      | zero => rw [h7,hK0] at h5; exact h5.elim
      | succ i =>
        rw [h7] at h5
        exact ⟨i,hL2 i ⟨h5,fun h8 => Nat.find_min h4 (by omega) (interior_subset h8)⟩⟩
    obtain ⟨j,hj⟩:=h6
    have h7: ∀ r,j % 3 = r % 3 → x ∈ Z fun j => j % 3 = r % 3:=fun r hr => by
      simp only [Z,mem_iUnion,exists_prop]; exact ⟨j,hr,hj⟩
    rcases (by omega: j % 3 = 0 % 3 ∨ j % 3 = 1 % 3 ∨ j % 3 = 2 % 3) with h | h | h
    exacts [Or.inl (Or.inl (h7 0 h)),Or.inl (Or.inr (h7 1 h)),Or.inr (h7 2 h)]
  · have h8: ∀ J,Z J ⊆ O:=fun J => iUnion_subset fun j => iUnion_subset fun _ =>
      (hL3 j).trans (hNO j)
    exact union_subset (union_subset (h8 _) (h8 _)) (h8 _)
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
end MO362233Germ
namespace MO362233Lagr
def Lagr {V: Type*} [AddCommGroup V] [Module ℝ V] (B: LinearMap.BilinForm ℝ V)
    (L: Submodule ℝ V): Prop:=∀ x,x ∈ L ↔ ∀ y ∈ L,B x y = 0
variable {ι: Type*} [Fintype ι]
noncomputable def dg (w: ι → ℝ): LinearMap.BilinForm ℝ (ι → ℝ):=
  LinearMap.mk₂ ℝ (fun x y => ∑ i,w i * x i * y i)
    (by
      intro x x' y
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (by
      intro c x y
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring)
    (by
      intro x y y'
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (by
      intro c x y
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring)
lemma dg_apply (w x y: ι → ℝ): dg w x y = ∑ i,w i * x i * y i:=rfl
lemma finrank_le (w: ι → ℝ) (hw: ∀ i,w i = 1 ∨ w i = -1) {L: Submodule ℝ (ι → ℝ)}
    (hL: Lagr (dg w) L): Module.finrank ℝ L ≤ Fintype.card {i // w i = 1}:=by
  classical
  let r: L →ₗ[ℝ] ({i // w i = 1} → ℝ):=
    (LinearMap.funLeft ℝ ℝ (Subtype.val: {i // w i = 1} → ι)).comp L.subtype
  have hr: Function.Injective r:=by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,hx⟩ h
    have h1: ∀ i,w i = 1 → x i = 0:=fun i hi => congrFun h ⟨i,hi⟩
    have h2: ∑ i,x i ^ 2 = 0:=by
      have h3:=(hL x).mp hx x hx
      rw [dg_apply] at h3
      rw [← neg_eq_zero,← Finset.sum_neg_distrib,← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hw i with hi | hi
      · rw [h1 i hi]; ring
      · rw [hi]; ring
    have h4:=(Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp h2
    apply Subtype.ext
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp (h4 i (Finset.mem_univ i))
  simpa using LinearMap.finrank_le_finrank_of_injective hr
lemma Lagr.congr {V V': Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {B: LinearMap.BilinForm ℝ V} {B': LinearMap.BilinForm ℝ V'} (e: V ≃ₗ[ℝ] V')
    (he: ∀ x y,B' (e x) (e y) = B x y) {L: Submodule ℝ V} (hL: Lagr B L):
    Lagr B' (L.map e.toLinearMap):=by
  intro x
  obtain ⟨x,rfl⟩:=e.surjective x
  constructor
  · rintro ⟨x',hx',hxx⟩ _ ⟨y,hy,rfl⟩
    have: x' = x:=e.injective hxx
    subst this
    exact (he _ _).trans ((hL _).mp hx' y hy)
  · intro h
    exact ⟨x,(hL x).mpr fun y hy => by rw [← he]; exact h _ ⟨y,hy,rfl⟩,rfl⟩
lemma Lagr.neg {V: Type*} [AddCommGroup V] [Module ℝ V] {B: LinearMap.BilinForm ℝ V}
    {L: Submodule ℝ V} (hL: Lagr B L): Lagr (-B) L:=by
  intro x
  rw [hL x]
  simp
end MO362233Lagr
namespace MO362233Lagr
lemma reduce {V: Type} [AddCommGroup V] [Module ℝ V] (B: LinearMap.BilinForm ℝ V)
    (hs: ∀ x y,B x y = B y x)
    (hr: ∀ f: V →ₗ[ℝ] ℝ,(∀ x,(∀ y,B x y = 0) → f x = 0) → ∃ u,∀ v,f v = B u v):
    ∃ (V₁: Submodule ℝ V) (π: V →ₗ[ℝ] V₁),FiniteDimensional ℝ V₁ ∧ (∀ x: V₁,π x = x) ∧
      (∀ x y,B (π x) y = B x y) ∧ ∀ x: V₁,(∀ y: V₁,B x y = 0) → x = 0:=by
  obtain ⟨V₁,hV⟩:=(LinearMap.ker B).exists_isCompl
  let π:=V₁.linearProjOfIsCompl _ hV.symm
  have h1: ∀ x: V₁,π x = x:=fun x => Submodule.linearProjOfIsCompl_apply_left _ _
  have h2: ∀ x y,B (π x) y = B x y:=fun x y => by
    have h3: π (x - π x) = 0:=by rw [map_sub,h1,sub_self]
    have h4: x - π x ∈ LinearMap.ker B:=by
      exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hV.symm).1 h3
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h4
    rw [← h4]
  have h5: ∀ x: V₁,(∀ y: V₁,B x y = 0) → x = 0:=fun x hx => by
    have: (x: V) ∈ LinearMap.ker B:=LinearMap.mem_ker.2 (LinearMap.ext fun y => by
      rw [LinearMap.zero_apply,hs,← h2,hs]; exact hx _)
    exact Subtype.ext ((Submodule.disjoint_def.1 hV.symm.disjoint) x x.2 this)
  refine ⟨V₁,π,?_,h1,h2,h5⟩
  by_contra h
  let Φ: V₁ →ₗ[ℝ] Module.Dual ℝ V₁:=(B.compl₁₂ V₁.subtype V₁.subtype)
  have h6: Function.Surjective Φ:=fun f => by
    obtain ⟨u,hu⟩:=hr (f ∘ₗ π) fun x hx => by
      have: π x = 0:=h5 _ fun y => by rw [h2]; exact hx _
      rw [LinearMap.comp_apply,this,map_zero]
    refine ⟨π u,LinearMap.ext fun v => ?_⟩
    change B (π u) v = f v
    rw [h2,← hu,LinearMap.comp_apply,h1]
  have h7: Cardinal.aleph0 ≤ Module.rank ℝ V₁:=by
    by_contra h8
    exact h (Module.rank_lt_aleph0_iff.1 (not_le.1 h8))
  exact absurd (LinearMap.rank_le_of_surjective Φ h6) (not_le.2 (rank_lt_rank_dual h7))
end MO362233Lagr
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] [TopologicalSpace Y]
theorem hom_loc {N: Set Y} (hN: IsOpen N) {F: Y × ℝ → X} (hF: ContinuousOn F (N ×ˢ univ))
    {G: Set X} (hG: ∀ y ∈ N,∀ t,F (y,t) ∈ G) {c: Cochain X p} (hc: δ c ∈ V G):
    pull (fun y => F (y,1)) c - pull (fun y => F (y,0)) c ∈ Ex N univ p:=by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · exact V_le_Ex _ _ _ fun _ h => h.elim
  let F': ↥N × ℝ → X:=fun y => F (y.1,y.2)
  have hF': Continuous F':=hF.comp_continuous (by fun_prop) fun y => ⟨y.1.2,trivial⟩
  have h1: pull F' c ∈ Cy univ (univ ×ˢ univ) p:=⟨fun x hx => absurd ⟨trivial,trivial⟩ hx.2,
    V_sub (V_pull (c:=δ c) hc isOpen_univ hF'.continuousOn) fun y _ => ⟨trivial,hG _ y.1.2 _⟩⟩
  have h2:=hom isClosed_univ h1 0 1
  let r: Y → ↥N:=fun y => if h: y ∈ N then ⟨y,h⟩ else ⟨y₀,hy₀⟩
  have hr: ∀ y (h: y ∈ N),r y = ⟨y,h⟩:=fun y h => dif_pos h
  have hrc: ContinuousOn r N:=by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_id (X:=↥N)).congr fun y => (hr y.1 y.2).symm
  have h3:=Ex_pull (O:=univ) (S:=univ) (O':=N) (S':=univ) hN hrc (fun _ _ => trivial)
    (fun _ _ => trivial) h2
  have h4: ∀ t: ℝ,pull (fun y => F (y,t)) c - pull r (pull (fun y => (y,t)) (pull F' c)) ∈ V N:=
    fun t => V_one hN fun s hs => sub_eq_zero.2 (congrArg c (funext fun x => by
      change F (s x,t) = F ((r (s x)).1,t); rw [hr _ (hs x)]))
  have:=add_mem h3 (V_le_Ex N univ p (sub_mem (h4 1) (h4 0)))
  convert this using 1
  rw [map_sub]; abel
lemma V_pullc {O: Set X} {c: Cochain X p} (hc: c ∈ V O) {g: Y → X} (hg: Continuous g):
    pull g c ∈ V (g ⁻¹' O):=V_sub (V_pull hc isOpen_univ hg.continuousOn) fun _ h => ⟨trivial,h⟩
lemma Ex_pullc {O: Set X}: ∀ {p: ℕ} {c: Cochain X p},c ∈ Ex O univ p → ∀ {g: Y → X},
    Continuous g → pull g c ∈ Ex (g ⁻¹' O) univ p
  | 0,_,hc,_,hg => V_pullc hc hg
  | p+1,_,hc,g,hg => by
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    exact Ex_open.2 ⟨pull g b,V_pullc hb hg⟩
end
noncomputable def cl (t: ℝ): ℝ:=max 0 (min 1 t)
lemma cl_c: Continuous cl:=by unfold cl; fun_prop
lemma cl0: cl 0 = 0:=by simp [cl]
lemma cl1: cl 1 = 1:=by simp [cl]
lemma cl_nn (t: ℝ): 0 ≤ cl t:=le_max_left _ _
lemma cl_le (t: ℝ): cl t ≤ 1:=max_le zero_le_one (min_le_left _ _)
variable [TopologicalSpace M]
def LP {T: Type} (g: M → ℝ) (J: M → T) (O: Set M) (x₀: M): Prop:=
  ∃ (β: M → ℝ) (R: M × ℝ → M),Continuous β ∧ Continuous R ∧ (∀ x,0 ≤ β x) ∧ 0 < β x₀ ∧
    (∀ x,R (x,0) = x) ∧ (∀ x s,0 ≤ s → s ≤ β x → g (R (x,s)) = g x + s) ∧
    (∀ x s,J (R (x,s)) = J x) ∧ ∀ x ∈ O,∀ s,R (x,s) ∈ O
theorem round {T: Type} {g: M → ℝ} {J: M → T} {O S: Set M} (hS: IsCompact S)
    (h: ∀ x ∈ S,LP g J O x): ∃ H: M × ℝ → M,Continuous H ∧ (∀ x,H (x,0) = x) ∧
      (∀ x t,g x ≤ g (H (x,t))) ∧ (∀ x ∈ S,∀ t,0 < t → g x < g (H (x,t))) ∧
      (∀ x t,J (H (x,t)) = J x) ∧ ∀ x ∈ O,∀ t,H (x,t) ∈ O:=by
  suffices h': ∃ (U: Set M) (H: M × ℝ → M),S ⊆ U ∧ Continuous H ∧ (∀ x,H (x,0) = x) ∧
      (∀ x t,g x ≤ g (H (x,t))) ∧ (∀ x t,H (x,t) ≠ x → g x < g (H (x,t))) ∧
      (∀ x ∈ U,∀ t,0 < t → g x < g (H (x,t))) ∧
      (∀ x t,J (H (x,t)) = J x) ∧ ∀ x ∈ O,∀ t,H (x,t) ∈ O by
    obtain ⟨U,H,h1,h2,h3,h4,-,h5,h6⟩:=h'
    exact ⟨H,h2,h3,h4,fun x hx => h5 x (h1 hx),h6⟩
  refine hS.induction_on (p:=fun S => ∃ (U: Set M) (H: M × ℝ → M),S ⊆ U ∧ Continuous H ∧
      (∀ x,H (x,0) = x) ∧ (∀ x t,g x ≤ g (H (x,t))) ∧ (∀ x t,H (x,t) ≠ x → g x < g (H (x,t))) ∧
      (∀ x ∈ U,∀ t,0 < t → g x < g (H (x,t))) ∧
      (∀ x t,J (H (x,t)) = J x) ∧ ∀ x ∈ O,∀ t,H (x,t) ∈ O)
    ⟨∅,Prod.fst,subset_rfl,continuous_fst,fun _ => rfl,fun _ _ => le_rfl,
      fun _ _ h => absurd rfl h,fun _ h => h.elim,fun _ _ => rfl,fun _ h _ => h⟩
    (fun S S' hSS ⟨U,H,h1,h2⟩ => ⟨U,H,hSS.trans h1,h2⟩) ?_ ?_
  · rintro S S' ⟨U,H,h1,h2,h3,h4,h5,h6,h7,h8⟩ ⟨U',H',h1',h2',h3',h4',h5',h6',h7',h8'⟩
    refine ⟨U ∪ U',fun z => H' (H z,z.2),union_subset_union h1 h1',by fun_prop,fun x => by
      simp only [h3,h3'],fun x t => (h4 x t).trans (h4' _ t),fun x t hx => ?_,fun x hx t ht => ?_,
      fun x t => (h7' _ t).trans (h7 x t),fun x hx t => h8' _ (h8 x hx t) t⟩
    · by_cases h: H (x,t) = x
      · simp only [h] at hx ⊢; exact h5' x t hx
      · exact (h5 x t h).trans_le (h4' _ t)
    · by_cases h: H (x,t) = x
      · rcases hx with hx | hx
        · exact (h6 x hx t ht).trans_le (h4' _ t)
        · simp only [h]; exact h6' x hx t ht
      · exact (h5 x t h).trans_le (h4' _ t)
  · intro x₀ hx₀
    obtain ⟨β,R,h1,h2,h3,h4,h5,h6,h7,h8⟩:=h x₀ hx₀
    have h9: ∀ x t,0 ≤ cl t * β x ∧ cl t * β x ≤ β x:=fun x t =>
      ⟨mul_nonneg (cl_nn t) (h3 x),mul_le_of_le_one_left (h3 x) (cl_le t)⟩
    have h10: ∀ x t,g (R (x,cl t * β x)) = g x + cl t * β x:=fun x t =>
      h6 _ _ (h9 x t).1 (h9 x t).2
    refine ⟨{x | 0 < β x},mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const h1).mem_nhds h4),
      {x | 0 < β x},fun z => R (z.1,cl z.2 * β z.1),subset_rfl,h2.comp (continuous_fst.prodMk
      ((cl_c.comp continuous_snd).mul (h1.comp continuous_fst))),fun x => by
        simp only [cl0,zero_mul,h5],fun x t => by simp only [h10]; linarith [(h9 x t).1],
      fun x t hx => ?_,fun x hx t ht => ?_,fun x t => h7 _ _,fun x hx t => h8 x hx _⟩
    · simp only [h10]
      have: cl t * β x ≠ 0:=fun h => hx (by simp only [h,h5])
      linarith [lt_of_le_of_ne (h9 x t).1 this.symm]
    · simp only [h10]
      have h11: 0 < cl t:=lt_max_of_lt_right (lt_min one_pos ht)
      linarith [mul_pos h11 (show 0 < β x from hx)]
theorem spread [CompactSpace M] [T2Space M] {T: Type} {g: M → ℝ} (hg: Continuous g) {J: M → T}
    {S O: Set M} (hS: IsClosed S) {a c: ℝ} (hSO: S ⊆ O)
    (hinv: ∀ x ∈ S,∀ y ∈ O,J y = J x → g x ≤ g y → y ∈ S)
    (h: ∀ x ∈ S,a ≤ g x → g x ≤ c → LP g J O x) {u: Cochain M p} (hu: δ u ∈ V S)
    (hc: u ∈ Ex (S ∩ {x | c < g x}) univ p): u ∈ Ex (S ∩ {x | a ≤ g x}) univ p:=by
  let S':=S ∩ {x | a ≤ g x ∧ g x ≤ c}
  have hS': IsCompact S':=(hS.inter ((isClosed_le continuous_const hg).inter
    (isClosed_le hg continuous_const))).isCompact
  obtain ⟨H,h1,h2,h3,h4,h5,h6⟩:=round hS' fun x hx => h x hx.1 hx.2.1 hx.2.2
  let Φ: M → M:=fun x => H (x,1)
  have hΦ: Continuous Φ:=by fun_prop
  have hHS: ∀ x ∈ S,∀ t,H (x,t) ∈ S:=fun x hx t =>
    hinv x hx _ (h6 x (hSO hx) t) (h5 x t) (h3 x t)
  obtain ⟨G,hG,hG',hG''⟩:=V_open (c:=δ u)
  obtain ⟨N,v,hN,hv,hSN,h0v,huv⟩:=generalized_tube_lemma hS.isCompact
    (isCompact_Icc (a:=(0: ℝ)) (b:=1)) (hG.preimage h1) (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩; exact hG'' _ (hu _ (hHS x hx t)))
  have h7: u - pull Φ u ∈ Ex S univ p:=by
    have:=hom_loc hN (F:=fun y => H (y.1,cl y.2)) (Continuous.continuousOn
      (h1.comp (continuous_fst.prodMk (cl_c.comp continuous_snd))))
      (fun y hy t => huv ⟨hy,h0v ⟨cl_nn t,cl_le t⟩⟩) hG'
    simp only [cl0,cl1,h2] at this
    have:=neg_mem (Ex_sub hSN _ this)
    rw [neg_sub] at this; exact this
  obtain ⟨r,hr,h8⟩: ∃ r > 0,∀ x ∈ S',r ≤ g (Φ x) - g x:=by
    rcases S'.eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨x,hx,hx'⟩:=hS'.exists_isMinOn hne (f:=fun x => g (Φ x) - g x) (by fun_prop)
      exact ⟨_,sub_pos.2 (h4 x hx 1 one_pos),fun y hy => hx' hy⟩
  have h9: ∀ m: ℕ,u ∈ Ex (S ∩ {x | c < g (Φ^[m] x)}) univ p:=by
    intro m
    induction m with
    | zero => exact hc
    | succ m ih =>
      have h10:=Ex_sub (O:=Φ ⁻¹' (S ∩ {x | c < g (Φ^[m] x)}))
        (O':=S ∩ {x | c < g (Φ^[m+1] x)}) (fun x hx => ⟨hHS x hx.1 1,by
        have:=hx.2; rwa [mem_setOf_eq,Function.iterate_succ_apply] at this⟩) _ (Ex_pullc ih hΦ)
      have:=add_mem (Ex_sub (O':=S ∩ {x | c < g (Φ^[m+1] x)}) inter_subset_left _ h7) h10
      rwa [sub_add_cancel] at this
  have h11: ∀ (m: ℕ),∀ x ∈ S,a ≤ g x → Φ^[m] x ∈ S ∧ g x ≤ g (Φ^[m] x) ∧
      (c < g (Φ^[m] x) ∨ g x + m * r ≤ g (Φ^[m] x)):=by
    intro m x hx hax
    induction m with
    | zero => exact ⟨hx,le_rfl,Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨i1,i2,i3⟩:=ih
      rw [Function.iterate_succ_apply']
      have i4:=h3 (Φ^[m] x) 1
      refine ⟨hHS _ i1 1,i2.trans i4,?_⟩
      by_cases h12: c < g (Φ^[m] x)
      · exact Or.inl (h12.trans_le i4)
      · have i5:=h8 _ ⟨i1,hax.trans i2,not_lt.1 h12⟩
        refine Or.inr ?_
        push_cast
        linarith [i3.resolve_left h12]
  obtain ⟨m,hm⟩:=exists_nat_gt ((c - a) / r)
  rw [div_lt_iff₀ hr] at hm
  refine Ex_sub (O:=S ∩ {x | c < g (Φ^[m] x)}) (O':=S ∩ {x | a ≤ g x})
    (fun x hx => ⟨hx.1,?_⟩) _ (h9 m)
  have hax: a ≤ g x:=hx.2
  rcases (h11 m x hx.1 hax).2.2 with h | h
  · exact h
  · exact (by linarith: c < g (Φ^[m] x))
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y: Type} {p q m n k: ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M]
lemma sd {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f: M → Z} {x₀: M}
    (hf: ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,Z) ∞ f x₀):
    HasStrictFDerivAt (f ∘ (chartAt (E n) x₀).symm)
      (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,Z) f x₀: E n →L[ℝ] Z) (chartAt (E n) x₀ x₀):=by
  have h1:=(contMDiffAt_iff.1 hf).2
  simp only [mfld_simps] at h1
  have h2:=(h1.contDiffAt Filter.univ_mem).hasStrictFDerivAt (by simp)
  have h3: mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,Z) f x₀ =
      fderiv ℝ (f ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x₀):=by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [mfld_simps,fderivWithin_univ]
    rfl
  rw [h3]; exact h2
variable [CompactSpace M] [T2Space M]
end MO362233Germ
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Top
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O U W: Set X} {N: Set Y} {T: Set Z} {p q r: ℕ} {f g: X → Y}
lemma positive_comm {x: H O} (hx: pureH q x) (hq: Even q) (hq0: 0 < q)
    (y: H O): Commute x y:=by
  induction y using cls_ind with
  | h0 => exact Commute.zero_right _
  | ha _ _ h k => exact h.add_right k
  | @hp p u hu =>
    obtain ⟨v,hv,rfl⟩:=hx
    change cls O v * cls O u = cls O u * cls O v
    obtain ⟨m,hm⟩: ∃ m,p+q = m+1:=⟨p+q-1,by omega⟩
    rw [cls_mul (r:=m+1) (by omega) hv hu,cls_mul hm.symm hu hv]
    apply cls_eq
    refine Ex_open.2 ⟨cup1 m u v,fun x hx ↦ ?_⟩
    obtain ⟨A,hA,hxA,h1⟩:=hu x hx
    obtain ⟨B,hB,hxB,h2⟩:=hv x hx
    refine ⟨A ∩ B,hA.inter hB,⟨hxA,hxB⟩,fun s hs hst ↦ sub_eq_zero.2 ?_⟩
    exact (delta_cup1 hm.symm hq hq0
      (fun f ↦ h1 _ (continuous_ps hs f) fun t ↦ (hst _).1)
      (fun f ↦ h2 _ (continuous_ps hs f) fun t ↦ (hst _).2)).symm
lemma pure_one (O: Set X): pureH 0 (1: H O):=⟨one,one_cy,rfl⟩
lemma pure_zero (O: Set X) (p: ℕ): pureH p (0: H O):=
  ⟨0,by rw [map_zero]; exact zero_mem _,map_zero _⟩
lemma pureH.pow {x: H O} (hx: pureH p x) (n: ℕ): pureH (p*n) (x^n):=by
  induction n with
  | zero => simpa using pure_one O
  | succ n ih => rw [pow_succ]; exact ih.mul hx (Nat.mul_succ _ _)
def projH (p: ℕ): H O →ₗ[ℝ] H O:=
  (DirectSum.lof ℝ ℕ (fun i ↦ ↥(piece O i)) p).comp (DirectSum.component ℝ ℕ _ p)
lemma projH_cls (a: Cochain X q):
    projH p (cls O a) = if q = p then cls O a else 0:=by
  by_cases he: q = p
  · subst q; rw [if_pos rfl]; erw [projH,cls,LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.component.lof_self]
  rw [if_neg he]
  erw [projH,cls,LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.component.of]
  rw [dif_neg he,map_zero]; rfl
lemma projH_pure (p: ℕ) (x: H O): pureH p (projH p x):=by
  induction x using cls_ind with
  | h0 => rw [map_zero]; exact pure_zero _ _
  | @hp n a ha =>
    rw [projH_cls]
    split
    · subst n; exact ⟨a,ha,rfl⟩
    · exact pure_zero _ _
  | ha x y hx hy => rw [map_add]; exact hx.add hy
lemma pureH.proj {x: H O} (hx: pureH q x) (p: ℕ):
    projH p x = if q = p then x else 0:=by
  obtain ⟨_,_,rfl⟩:=hx
  exact projH_cls _
structure Arrow (O: Set X) (N: Set Y) (f: X → Y): Prop where
  src: IsOpen O
  cont: ContinuousOn f O
  maps: MapsTo f O N
lemma Arrow.comp {g: Y → Z} (hg: Arrow N T g) (hf: Arrow O N f):
    Arrow O T (g ∘ f):=
  ⟨hf.src,hg.cont.comp hf.cont hf.maps,hg.maps.comp hf.maps⟩
lemma Arrow.cyc (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    δ (pull f a) ∈ V O:=
  V_sub (V_pull ha h.src h.cont) fun _ hx ↦ ⟨hx,h.maps hx⟩
lemma Arrow.ex (h: Arrow O N f) {a: Cochain Y p} (ha: a ∈ Ex N univ p):
    pull f a ∈ Ex O univ p:=Ex_pull h.src h.cont h.maps (subset_univ _) ha
def act0 (O: Set X) (N: Set Y) (f: X → Y): H N →ₗ[ℝ] H O:=
  op N fun _ ↦ (cls O).comp (pull f)
lemma act0_cls (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    act0 O N f (cls N a) = cls O (pull f a):=
  op_cls (fun _ ↦ (cls O).comp (pull f)) ha fun _ hb ↦ cls_zero (h.ex hb)
def act (h: Arrow O N f): H N →ₐ[ℝ] H O:=
  AlgHom.ofLinearMap (act0 O N f) (act0_cls h one_cy) (by
    change ∀ x y,act0 O N f (x*y) = act0 O N f x * act0 O N f y
    intro x y
    induction x using cls_ind with
    | h0 => simp
    | ha x z hx hz => simp only [add_mul,map_add,hx,hz]
    | hp a ha =>
      induction y using cls_ind with
      | h0 => simp
      | ha y z hy hz => simp only [mul_add,map_add,hy,hz]
      | hp b hb =>
        rw [cls_mul rfl ha hb,act0_cls h (cu_cy rfl ha hb),pull_cu,
          act0_cls h ha,act0_cls h hb,cls_mul rfl (h.cyc ha) (h.cyc hb)])
lemma act_cls (h: Arrow O N f) {a: Cochain Y p} (ha: δ a ∈ V N):
    act h (cls N a) = cls O (pull f a):=act0_cls h ha
lemma pureH.act {x: H N} (hx: pureH p x) (h: Arrow O N f):
    pureH p (act h x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨_,h.cyc ha,(act_cls h ha).symm⟩
lemma act_proj (h: Arrow O N f) (x: H N) (p: ℕ):
    act h (projH p x) = projH p (act h x):=by
  induction x using cls_ind with
  | h0 => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hp a ha => rw [projH_cls,act_cls h ha,projH_cls]; split <;> simp [act_cls h ha]
lemma act_comp {g: Y → Z} (hg: Arrow N T g) (hf: Arrow O N f) (x: H T):
    act hf (act hg x) = act (hg.comp hf) x:=by
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => rw [act_cls hg ha,act_cls hf (hg.cyc ha),act_cls _ ha]; rfl
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma act_congr (hf: Arrow O N f) (hg: Arrow O N g) (e: EqOn f g O) (x: H N):
    act hf x = act hg x:=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ hx hy => simp only [map_add,hx,hy]
  | hp a ha =>
    rw [act_cls hf ha,act_cls hg ha]
    apply cls_eq
    refine V_le_Ex _ _ _ fun x hx ↦ ⟨O,hf.src,hx,fun s _ hs ↦ sub_eq_zero.mpr ?_⟩
    exact congrArg a (funext fun t ↦ e (hs t))
def incH (ho: IsOpen U) (h: U ⊆ O): Arrow U O id:=⟨ho,continuousOn_id,h⟩
def res (ho: IsOpen U) (h: U ⊆ O): H O →ₐ[ℝ] H U:=act (incH ho h)
lemma res_cls (ho: IsOpen U) (h: U ⊆ O) {a: Cochain X p} (ha: δ a ∈ V O):
    res ho h (cls O a) = cls U a:=act_cls (incH ho h) ha
lemma res_refl (ho: IsOpen O) (x: H O): res ho Subset.rfl x = x:=by
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => exact res_cls ho _ ha
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma res_comp (ho: IsOpen U) (hu: IsOpen W) (h: U ⊆ O) (k: W ⊆ U) (x: H O):
    res hu k (res ho h x) = res hu (k.trans h) x:=act_comp _ _ _
lemma act_hom (hf: Arrow O N f) (hg: Arrow O N g)
    (F: X × ℝ → Y) (hF: ContinuousOn F (O ×ˢ univ)) (hN: ∀ x ∈ O,∀ t,F (x,t) ∈ N)
    (h0: ∀ x ∈ O,F (x,0) = f x) (h1: ∀ x ∈ O,F (x,1) = g x) (x: H N):
    act hf x = act hg x:=by
  have h (t: ℝ): Arrow O N (fun x ↦ F (x,t)):=
    ⟨hf.src,hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx,trivial⟩,
      fun _ hx ↦ hN _ hx t⟩
  rw [← act_congr (h 0) hf h0,← act_congr (h 1) hg h1]
  symm
  induction x using cls_ind with
  | h0 => simp
  | hp a ha => rw [act_cls _ ha,act_cls _ ha]; exact cls_eq (hom_loc hf.src hF hN ha)
  | ha _ _ hx hy => simp only [map_add,hx,hy]
lemma act_id {f: X → X} (hf: Arrow O O f) (he: EqOn f id O) (x: H O): act hf x = x:=
  (act_congr hf (incH hf.src Subset.rfl) he x).trans (res_refl hf.src x)
lemma act_equiv (hf: Arrow O N f) {r: Y → X} (hr: Arrow N O r)
    (h: EqOn (r ∘ f) id O) (k: EqOn (f ∘ r) id N): Bijective (act hf):=
  ⟨LeftInverse.injective (g:=act hr) (fun x ↦ by rw [act_comp,act_id _ k]),
    RightInverse.surjective (g:=act hr) (fun x ↦ by rw [act_comp,act_id _ h])⟩
lemma exact_diff {p: ℕ} (O: Set X) (b: Cochain X p): δ b ∈ Ex O univ (p+1):=
  by exact Ex_open.mpr ⟨b,by rw [sub_self]; exact zero_mem _⟩
lemma pureH.represent {x: H O} (hx: pureH p x) (hu: IsOpen U) (h: U ⊆ O)
    (hz: res hu h x = 0):
    ∃ a: Cochain X p,δ a ∈ V O ∧ cls O a = x ∧ a ∈ V U:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [res_cls hu h ha,cls_zero_iff (V_mono h ha)] at hz
  cases p with
  | zero => exact ⟨a,ha,rfl,hz⟩
  | succ n =>
    obtain ⟨b,hb⟩:=Ex_open.mp hz
    have e:=exact_diff O b
    exact ⟨_,by rw [map_sub]; exact sub_mem ha (Ex_cy e),
      by rw [map_sub,cls_zero e,sub_zero],hb⟩
lemma cover_mul {x y: H O} (hx: pureH p x) (hy: pureH q y)
    (hu: IsOpen U) (hw: IsOpen W) (h: U ⊆ O) (k: W ⊆ O)
    (hc: O ⊆ U ∪ W) (ex: res hu h x = 0) (ey: res hw k y = 0): x*y = 0:=by
  obtain ⟨a,ha,rfl,ea⟩:=hx.represent hu h ex
  obtain ⟨b,hb,rfl,eb⟩:=hy.represent hw k ey
  rw [cls_mul rfl ha hb]
  exact cls_zero (V_le_Ex _ _ _ (V_mono hc (V_union (V_cul ea _) (V_cur _ eb))))
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {p q: ℕ}
structure MV (O U W T: Set X): Prop where
  u: IsOpen U
  w: IsOpen W
  union: U ∪ W = O
  inter: U ∩ W = T
namespace MV
variable (m: MV O U W T)
include m
lemma o: IsOpen O:=m.union ▸ m.u.union m.w
lemma t: IsOpen T:=m.inter ▸ m.u.inter m.w
lemma uo: U ⊆ O:=m.union ▸ subset_union_left
lemma wo: W ⊆ O:=m.union ▸ subset_union_right
lemma tu: T ⊆ U:=m.inter ▸ inter_subset_left
lemma tw: T ⊆ W:=m.inter ▸ inter_subset_right
lemma toO: T ⊆ O:=m.tu.trans m.uo
lemma van {a: Cochain X p} (h: a ∈ V U) (k: a ∈ V W): a ∈ V O:=
  m.union ▸ V_union h k
variable [CompletelyNormalSpace X]
lemma sep: ∃ L: Set X,U ∩ closure L ⊆ T ∧ W ∩ closure Lᶜ ⊆ T:=by
  have h1: closure (W \ U) ⊆ Uᶜ:=closure_minimal (diff_subset_compl _ _) m.u.isClosed_compl
  have h2: closure (U \ W) ⊆ Wᶜ:=closure_minimal (diff_subset_compl _ _) m.w.isClosed_compl
  obtain ⟨L,hL,K,hK,h⟩:=Filter.disjoint_iff.mp (completely_normal
    (show Disjoint (closure (W \ U)) (U \ W) from disjoint_left.mpr fun _ a b ↦ h1 a b.1)
    (disjoint_left.mpr fun _ a b ↦ h2 b a.1))
  refine ⟨L,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · rw [← m.inter]
    refine ⟨hx.1,by_contra fun hn ↦ ?_⟩
    have e: L ⊆ (interior K)ᶜ:=fun _ a b ↦ disjoint_left.mp h a (interior_subset b)
    exact closure_minimal e isOpen_interior.isClosed_compl hx.2
      (subset_interior_iff_mem_nhdsSet.mpr hK ⟨hx.1,hn⟩)
  · rw [← m.inter]
    refine ⟨by_contra fun hn ↦ ?_,hx.1⟩
    rw [closure_compl] at hx
    exact hx.2 (subset_interior_iff_mem_nhdsSet.mpr hL ⟨hx.1,hn⟩)
def L:=m.sep.choose
lemma left {a: Cochain X p} (h: a ∈ V T): cut m.L a ∈ V U:=
  V_cut' (V_mono m.sep.choose_spec.1 h)
lemma right {a: Cochain X p} (h: a ∈ V T): cut m.Lᶜ a ∈ V W:=
  V_cut' (V_mono m.sep.choose_spec.2 h)
lemma glue {a b: Cochain X p} (h: a - b ∈ V T):
    ∃ c,c - a ∈ V U ∧ c - b ∈ V W:=by
  refine ⟨a - cut m.L (a-b),by rw [sub_right_comm,sub_self,zero_sub]; exact neg_mem (m.left h),?_⟩
  rw [sub_right_comm,← eq_sub_of_add_eq' (cut_compl m.L (a-b))]
  exact m.right h
def j (p: ℕ): Cochain X p →ₗ[ℝ] Cochain X (p+1):=cu (p+1) (δ (chi m.L))
lemma j₁ {a: Cochain X p} (ha: δ a ∈ V T): m.j p a - δ (cut m.L a) ∈ V U:=by
  rw [δ_cut,j,sub_add_cancel_left]
  exact neg_mem (m.left ha)
lemma j₂ {a: Cochain X p} (ha: δ a ∈ V T):
    m.j p a - δ (cut m.L a - a) ∈ V W:=by
  rw [map_sub,δ_cut,j,sub_sub_eq_add_sub,add_sub_add_left_eq_sub]
  rw [← eq_sub_of_add_eq' (cut_compl m.L (δ a))]
  exact m.right ha
lemma jcy {a: Cochain X p} (ha: δ a ∈ V T): δ (m.j p a) ∈ V O:=by
  have e:=V_δ (m.j₁ ha)
  have f:=V_δ (m.j₂ ha)
  rw [map_sub,δδ,sub_zero] at e f
  exact m.van e f
lemma jrel {a b: Cochain X p} {z: Cochain X (p+1)}
    (ha: z - δ a ∈ V U) (hb: z - δ b ∈ V W):
    cls O (m.j p (a-b)) = cls O z:=by
  have hc: δ (a-b) ∈ V T:=by
    have e:=sub_mem (V_mono m.tw hb) (V_mono m.tu ha)
    rw [map_sub]; rwa [sub_sub_sub_cancel_left] at e
  apply cls_eq
  refine Ex_open.mpr ⟨cut m.L (a-b) - a,m.van ?_ ?_⟩
  · rw [map_sub δ,sub_sub_sub_comm]
    exact sub_mem (m.j₁ hc) ha
  · have e:=sub_mem (m.j₂ hc) hb
    rw [map_sub δ,map_sub δ] at e
    rw [map_sub δ]
    convert e using 1
    abel
lemma jex {a: Cochain X p} (ha: a ∈ Ex T univ p): cls O (m.j p a) = 0:=by
  have v {b: Cochain X p} (hb: b ∈ V T): cls O (m.j p b) = 0:=by
    apply cls_zero
    refine V_le_Ex _ _ _ (m.van ?_ ?_)
    · exact sub_add_cancel (m.j p b) (δ (cut m.L b)) ▸
        add_mem (m.j₁ (V_δ hb)) (V_δ (m.left hb))
    · have e:=m.j₂ (V_δ hb)
      rw [show cut m.L b - b = -cut m.Lᶜ b by
        rw [← neg_sub,← eq_sub_of_add_eq' (cut_compl m.L b)]] at e
      simpa using add_mem e (V_δ (neg_mem (m.right hb)))
  cases p with
  | zero => exact v ha
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.mp ha
    have e:=m.jrel (a:=δ b) (b:=0) (z:=0)
      (by rw [δδ,sub_zero]; exact zero_mem _) (by simp)
    rw [sub_zero,map_zero] at e
    have f:=v hb
    rwa [map_sub,map_sub,e,sub_zero] at f
def D: H T →ₗ[ℝ] H O:=op T fun p ↦ (cls O).comp (m.j p)
lemma D_cls {a: Cochain X p} (ha: δ a ∈ V T):
    m.D (cls T a) = cls O (m.j p a):=
  op_cls (fun p ↦ (cls O).comp (m.j p)) ha fun _ hb ↦ m.jex hb
lemma D_pure {x: H T} (hx: pureH p x): pureH (p+1) (m.D x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨_,m.jcy ha,(m.D_cls ha).symm⟩
lemma D_mul (x: H T) (y: H O):
    m.D (x * res m.t m.toO y) = m.D x * y:=by
  induction x using cls_ind with
  | h0 => simp
  | ha a b h k => simp only [add_mul,map_add,h,k]
  | @hp p a ha =>
    induction y using cls_ind with
    | h0 => simp
    | ha b c h k => simp only [mul_add,map_add,h,k]
    | @hp q b hb =>
      have he:=V_mono m.toO hb
      rw [res_cls _ _ hb,cls_mul rfl ha he,m.D_cls (cu_cy rfl ha he),m.D_cls ha,
        cls_mul (r:=p+q+1) (by omega) (m.jcy ha) hb]
      unfold j
      rw [cu_assoc _ _ _ (by omega) rfl (by omega)]
lemma D_lift {a b: Cochain X p} {z: Cochain X (p+1)}
    (ha: z - δ a ∈ V U) (hb: z - δ b ∈ V W):
    δ (a-b) ∈ V T ∧ m.D (cls T (a-b)) = cls O z:=by
  have e:=sub_mem (V_mono m.tw hb) (V_mono m.tu ha)
  rw [sub_sub_sub_cancel_left,← map_sub] at e
  exact ⟨e,(m.D_cls e).trans (m.jrel ha hb)⟩
lemma D_zero (x: H U) (y: H W):
    m.D (res m.t m.tu x - res m.t m.tw y) = 0:=by
  rw [map_sub]
  suffices h: m.D (res m.t m.tu x) = 0 by
    rw [h,zero_sub,neg_eq_zero]
    induction y using cls_ind with
    | h0 => simp
    | ha _ _ a b => simp [map_add,a,b]
    | hp b hb =>
      rw [res_cls _ _ hb]
      simpa using (m.D_lift (a:=0) (b:=b) (z:=0) (by simp)
        (by rw [zero_sub]; exact neg_mem hb)).2
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ a b => simp [map_add,a,b]
  | hp a ha =>
    rw [res_cls _ _ ha]
    simpa using (m.D_lift (a:=a) (b:=0) (z:=0)
      (by rw [zero_sub]; exact neg_mem ha) (by simp)).2
lemma zero_D (x: H T):
    res m.u m.uo (m.D x) = 0 ∧ res m.w m.wo (m.D x) = 0:=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ h k => simp [map_add,h.1,h.2,k.1,k.2]
  | hp a ha =>
    rw [m.D_cls ha,res_cls _ _ (m.jcy ha),res_cls _ _ (m.jcy ha)]
    exact ⟨cls_zero (Ex_open.mpr ⟨_,m.j₁ ha⟩),cls_zero (Ex_open.mpr ⟨_,m.j₂ ha⟩)⟩
lemma from_D {x: H O} (hx: pureH (p+1) x)
    (hu: res m.u m.uo x = 0) (hw: res m.w m.wo x = 0):
    ∃ a,pureH p a ∧ m.D a = x:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.uo hz)] at hu
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.wo hz)] at hw
  obtain ⟨a,ha⟩:=Ex_open.mp hu
  obtain ⟨b,hb⟩:=Ex_open.mp hw
  exact ⟨_,⟨_,(m.D_lift ha hb).1,rfl⟩,(m.D_lift ha hb).2⟩
lemma zero_0 {x: H O} (hx: pureH 0 x)
    (hu: res m.u m.uo x = 0) (hw: res m.w m.wo x = 0): x = 0:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.uo hz)] at hu
  rw [res_cls _ _ hz,cls_zero_iff (V_mono m.wo hz)] at hw
  exact cls_zero (m.van hu hw)
lemma to_D {x: H T} (hx: pureH p x) (h: m.D x = 0):
    ∃ a b,pureH p a ∧ pureH p b ∧ res m.t m.tu a - res m.t m.tw b = x:=by
  obtain ⟨z,hz,rfl⟩:=hx
  rw [m.D_cls hz,cls_zero_iff (m.jcy hz)] at h
  obtain ⟨c,hc⟩:=Ex_open.mp h
  have e:=sub_mem (V_mono m.uo hc) (m.j₁ hz)
  have f:=sub_mem (V_mono m.wo hc) (m.j₂ hz)
  rw [sub_sub_sub_cancel_left,← map_sub] at e f
  refine ⟨_,_,⟨_,e,rfl⟩,⟨_,f,rfl⟩,?_⟩
  rw [res_cls _ _ e,res_cls _ _ f,← map_sub,sub_sub_sub_cancel_right,sub_sub_cancel]
lemma match_res {x: H U} {y: H W} (hx: pureH p x) (hy: pureH p y)
    (h: res m.t m.tu x = res m.t m.tw y):
    ∃ z,pureH p z ∧ res m.u m.uo z = x ∧ res m.w m.wo z = y:=by
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  rw [res_cls _ _ ha,res_cls _ _ hb,← sub_eq_zero,← map_sub,cls_zero_iff
    (by rw [map_sub]; exact sub_mem (V_mono m.tu ha) (V_mono m.tw hb))] at h
  suffices g: ∃ d,d - a ∈ Ex U univ p ∧ d - b ∈ Ex W univ p by
    obtain ⟨d,hd,he⟩:=g
    have hf:=m.van (by simpa using add_mem (Ex_cy hd) ha)
      (by simpa using add_mem (Ex_cy he) hb)
    exact ⟨_,⟨_,hf,rfl⟩,(res_cls _ _ hf).trans (cls_eq hd),(res_cls _ _ hf).trans (cls_eq he)⟩
  cases p with
  | zero => exact m.glue h
  | succ p =>
    obtain ⟨c,hc⟩:=Ex_open.mp h
    rw [sub_right_comm] at hc
    obtain ⟨d,hd,he⟩:=m.glue hc
    exact ⟨d,Ex_open.mpr ⟨-c,by rw [map_neg,sub_neg_eq_add]; convert hd using 1; abel⟩,
      V_le_Ex _ _ _ he⟩
lemma natural [CompletelyNormalSpace Y] {A B C E: Set Y} (n: MV A B C E) {f: X → Y}
    (hf: Arrow O A f) (hu: Arrow U B f) (hw: Arrow W C f) (ht: Arrow T E f)
    (x: H E): m.D (act ht x) = act hf (n.D x):=by
  induction x using cls_ind with
  | h0 => simp
  | ha _ _ h k => simp only [map_add,h,k]
  | hp a ha =>
    rw [act_cls ht ha,n.D_cls ha,act_cls hf (n.jcy ha)]
    have e:=V_sub (V_pull (n.j₁ ha) m.u hu.cont) fun _ hx ↦ ⟨hx,hu.maps hx⟩
    have g:=V_sub (V_pull (n.j₂ ha) m.w hw.cont) fun _ hx ↦ ⟨hx,hw.maps hx⟩
    rw [map_sub,← δ_pull] at e g
    have h:=(m.D_lift e g).2
    rwa [map_sub (pull f),sub_sub_cancel] at h
end MV
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {A B C J: Set Y} {p q r d: ℕ} {f: Y → X}
variable {ι: Type} [Fintype ι] {w: ι → ℕ}
def Grade (w p: ℕ) (x: H O):=(∃ q,q+w=p ∧ pureH q x) ∨ x = 0
lemma Grade.of_le {x: H O} (h: Grade r p x) (hr: r ≤ p): pureH (p-r) x:=by
  rcases h with ⟨q,e,hq⟩|rfl
  · rwa [show p-r=q by omega]
  · exact pure_zero _ _
lemma Grade.sub {x y: H O} (h: Grade r p x) (k: Grade r p y): Grade r p (x-y):=by
  by_cases he: r ≤ p
  · refine .inl ⟨p-r,by omega,?_⟩
    simpa [sub_eq_add_neg] using (h.of_le he).add ((k.of_le he).smul (-1))
  right
  rcases h with ⟨_,_,_⟩|rfl
  · omega
  rcases k with ⟨_,_,_⟩|rfl
  · omega
  exact sub_zero _
lemma Grade.res {x: H O} (h: Grade r p x) (hu: IsOpen U) (k: U ⊆ O):
    Grade r p (res hu k x):=by
  rcases h with ⟨q,e,hq⟩|rfl
  · exact .inl ⟨q,e,hq.act (incH hu k)⟩
  · exact .inr (map_zero _)
lemma pure_sum {g: ι → H O} (hg: ∀ i,pureH p (g i)): pureH p (∑ i,g i):=
  Finset.sum_induction _ _ (fun _ _ ↦ pureH.add) (pure_zero _ _) (fun i _ ↦ hg i)
def exH (hf: Arrow A O f) (b: ι → H A) (x: ι → H O):=∑ i,act hf (x i) * b i
def HB (d: ℕ) (w: ι → ℕ) (hf: Arrow A O f) (b: ι → H A): Prop:=
  ∀ ⦃p: ℕ⦄,p ≤ d → ∀ ⦃y: H A⦄,pureH p y →
    ∃! x: ι → H O,(∀ i,Grade (w i) p (x i)) ∧ exH hf b x = y
variable {hf: Arrow A O f} {b: ι → H A}
lemma exH_pure (hf: Arrow A O f) (hb: ∀ i,pureH (w i) (b i))
    {x: ι → H O} (hx: ∀ i,Grade (w i) p (x i)): pureH p (exH hf b x):=by
  apply pure_sum
  intro i
  rcases hx i with ⟨q,e,hq⟩|h
  · exact (hq.act hf).mul (hb i) e.symm
  · rw [h,map_zero,zero_mul]; exact pure_zero _ _
lemma exH_sub (hf: Arrow A O f) (b: ι → H A) (x y: ι → H O):
    exH hf b (fun i ↦ x i - y i) = exH hf b x - exH hf b y:=by
  simp only [exH,map_sub,sub_mul,Finset.sum_sub_distrib]
lemma exH_res (hf: Arrow A O f) (hu: Arrow B U f) (h: IsOpen U)
    (k: U ⊆ O) (l: B ⊆ A) (b: ι → H A) (x: ι → H O):
    exH hu (fun i ↦ res hu.src l (b i)) (fun i ↦ res h k (x i)) =
      res hu.src l (exH hf b x):=by
  simp only [exH,map_sum,map_mul,res,act_comp]
lemma HB.inj (hh: HB d w hf b) (hb: ∀ i,pureH (w i) (b i))
    (hp: p ≤ d) {x y: ι → H O} (hx: ∀ i,Grade (w i) p (x i))
    (hy: ∀ i,Grade (w i) p (y i)) (he: exH hf b x = exH hf b y): x = y:=
  (hh hp (exH_pure hf hb hy)).unique ⟨hx,he⟩ ⟨hy,rfl⟩
lemma HB.zero (hh: HB d w hf b) (hp: p ≤ d) {x: ι → H O}
    (hx: ∀ i,Grade (w i) p (x i)) (he: exH hf b x = 0): ∀ i,x i = 0:=by
  have h: x = fun _ ↦ 0:=
    (hh hp (pure_zero _ _)).unique ⟨hx,he⟩ ⟨fun _ ↦ .inr rfl,by simp [exH]⟩
  exact fun i ↦ congrFun h i
namespace MV
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
variable (m: MV O U W T) (n: MV A B C J)
include m
lemma d_grade {x: H T} (h: Grade r p x): Grade r (p+1) (m.D x):=by
  rcases h with ⟨q,e,hq⟩|rfl
  · exact .inl ⟨q+1,by omega,m.D_pure hq⟩
  · exact .inr (map_zero _)
lemma grade_from {x: H O} (h: Grade r (p+1) x) (hu: res m.u m.uo x = 0)
    (hw: res m.w m.wo x = 0): ∃ a,Grade r p a ∧ m.D a = x:=by
  rcases h with ⟨q,e,hq⟩|rfl
  · cases q with
    | zero => exact ⟨0,.inr rfl,(map_zero _).trans (m.zero_0 hq hu hw).symm⟩
    | succ q =>
      obtain ⟨a,ha,he⟩:=m.from_D hq hu hw
      exact ⟨a,.inl ⟨_,by omega,ha⟩,he⟩
  · exact ⟨0,.inr rfl,map_zero _⟩
lemma grade_zero {x: H O} (h: Grade r 0 x) (hu: res m.u m.uo x = 0)
    (hw: res m.w m.wo x = 0): x = 0:=by
  rcases h with ⟨q,e,hq⟩|h
  · exact m.zero_0 (by rwa [show 0=q by omega]) hu hw
  · exact h
lemma grade_match {x: H U} {y: H W} (hx: Grade r p x) (hy: Grade r p y)
    (he: res m.t m.tu x = res m.t m.tw y):
    ∃ z,Grade r p z ∧ res m.u m.uo z = x ∧ res m.w m.wo z = y:=by
  by_cases hl: r ≤ p
  · obtain ⟨z,hz,h⟩:=m.match_res (hx.of_le hl) (hy.of_le hl) he
    exact ⟨z,.inl ⟨_,by omega,hz⟩,h⟩
  rcases hx with ⟨_,_,_⟩|rfl
  · omega
  rcases hy with ⟨_,_,_⟩|rfl
  · omega
  exact ⟨0,.inr rfl,map_zero _,map_zero _⟩
lemma d_expand (hf: Arrow A O f) (hu: Arrow B U f) (hw: Arrow C W f)
    (ht: Arrow J T f) (b: ι → H A) (x: ι → H T):
    n.D (exH ht (fun i ↦ res n.t n.toO (b i)) x) =
    exH hf b (fun i ↦ m.D (x i)):=by
  simp only [exH,map_sum,n.D_mul,n.natural m hf hu hw ht]
lemma hb_union (hf: Arrow A O f) (hu: Arrow B U f) (hw: Arrow C W f)
    (ht: Arrow J T f) (hb: ∀ i,pureH (w i) (b i))
    (hh: HB d w hu (fun i ↦ res n.u n.uo (b i)))
    (hk: HB d w hw (fun i ↦ res n.w n.wo (b i)))
    (hg: HB d w ht (fun i ↦ res n.t n.toO (b i))):
    HB d w hf b:=by
  intro p hp y hy
  let bu:=fun i ↦ res n.u n.uo (b i)
  let bw:=fun i ↦ res n.w n.wo (b i)
  let bt:=fun i ↦ res n.t n.toO (b i)
  have eu (x: ι → H U):
      exH ht bt (fun i ↦ res m.t m.tu (x i)) = res n.t n.tu (exH hu bu x):=by
    rw [← exH_res hu ht m.t m.tu n.tu]
    simp only [bu,bt,res_comp]
  have ew (x: ι → H W):
      exH ht bt (fun i ↦ res m.t m.tw (x i)) = res n.t n.tw (exH hw bw x):=by
    rw [← exH_res hw ht m.t m.tw n.tw]
    simp only [bw,bt,res_comp]
  have uniq (z: ι → H O) (hz: ∀ i,Grade (w i) p (z i)) (he: exH hf b z = 0):
      ∀ i,z i = 0:=by
    have hu0:=hh.zero hp (fun i ↦ (hz i).res m.u m.uo)
      (by rw [exH_res hf hu m.u m.uo n.uo,he,map_zero])
    have hw0:=hk.zero hp (fun i ↦ (hz i).res m.w m.wo)
      (by rw [exH_res hf hw m.w m.wo n.wo,he,map_zero])
    cases p with
    | zero => exact fun i ↦ m.grade_zero (hz i) (hu0 i) (hw0 i)
    | succ p =>
      choose a ha ea using fun i ↦ m.grade_from (hz i) (hu0 i) (hw0 i)
      have ep: p ≤ d:=by omega
      obtain ⟨x,y',hx,hy',eq⟩:=n.to_D
        (exH_pure ht (b:=bt) (fun i ↦ (hb i).act (incH n.t n.toO)) ha)
        (by rw [m.d_expand n hf hu hw ht b a,show (fun i ↦ m.D (a i)) = z from funext ea,he])
      obtain ⟨u,⟨gu,eu'⟩⟩:=(hh ep hx).exists
      obtain ⟨v,⟨gv,ev'⟩⟩:=(hk ep hy').exists
      have eax:=hg.inj (fun i ↦ (hb i).act (incH n.t n.toO)) ep
        (fun i ↦ ((gu i).res m.t m.tu).sub ((gv i).res m.t m.tw)) ha
        (by rw [exH_sub,eu,ew,eu',ev',eq])
      intro i
      rw [← ea,← eax]
      exact m.D_zero _ _
  obtain ⟨u,⟨gu,eu'⟩⟩:=(hh hp (hy.act (incH n.u n.uo))).exists
  obtain ⟨v,⟨gv,ev'⟩⟩:=(hk hp (hy.act (incH n.w n.wo))).exists
  change exH hu bu u = res n.u n.uo y at eu'
  change exH hw bw v = res n.w n.wo y at ev'
  have e:=hg.inj (fun i ↦ (hb i).act (incH n.t n.toO)) hp
    (fun i ↦ (gu i).res m.t m.tu) (fun i ↦ (gv i).res m.t m.tw)
    (by rw [eu,ew,eu',ev',res_comp,res_comp])
  choose z hz zu zw using fun i ↦ m.grade_match (gu i) (gv i) (congrFun e i)
  suffices he: ∃ x,(∀ i,Grade (w i) p (x i)) ∧ exH hf b x = y by
    obtain ⟨x,hx,ex⟩:=he
    refine ⟨x,⟨hx,ex⟩,fun x' h ↦ funext fun i ↦ sub_eq_zero.mp ?_⟩
    exact uniq _ (fun i ↦ (h.1 i).sub (hx i)) (by rw [exH_sub,h.2,ex,sub_self]) i
  have h: pureH p (exH hf b z - y):=by
    simpa [sub_eq_add_neg] using (exH_pure hf hb hz).add (hy.smul (-1))
  have a: res n.u n.uo (exH hf b z - y) = 0:=by
    rw [map_sub,← exH_res hf hu m.u m.uo n.uo,funext zu,eu',sub_self]
  have c: res n.w n.wo (exH hf b z - y) = 0:=by
    rw [map_sub,← exH_res hf hw m.w m.wo n.wo,funext zw,ev',sub_self]
  cases p with
  | zero => exact ⟨z,hz,sub_eq_zero.mp (n.zero_0 h a c)⟩
  | succ p =>
    obtain ⟨s,hs,es⟩:=n.from_D h a c
    obtain ⟨u',⟨gu',eu''⟩⟩:=(hg (by omega: p ≤ d) hs).exists
    refine ⟨_,fun i ↦ (hz i).sub (m.d_grade (gu' i)),?_⟩
    rw [exH_sub,← m.d_expand n hf hu hw ht,eu'',es,sub_sub_cancel]
end MV
lemma H_empty (x: H (∅: Set X)): x = 0:=by
  induction x using cls_ind with
  | h0 => rfl
  | ha _ _ h k => rw [h,k,zero_add]
  | hp _ _ => exact cls_zero (V_le_Ex _ _ _ (fun _ e ↦ e.elim))
lemma Arrow.all (h: Continuous f): Arrow univ univ f:=
  ⟨isOpen_univ,h.continuousOn,mapsTo_univ _ _⟩
lemma Arrow.pre (h: Continuous f) (hu: IsOpen U): Arrow (f ⁻¹' U) U f:=
  ⟨hu.preimage h,h.continuousOn,fun _ hx ↦ hx⟩
def Over (d: ℕ) (w: ι → ℕ) (h: Continuous f) (b: ι → H (univ: Set Y)) (O: Set X):=
  ∀ (U: Set X) (hu: IsOpen U),U ⊆ O →
    HB d w (Arrow.pre h hu) (fun i ↦ res (hu.preimage h) (subset_univ _) (b i))
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
variable {h: Continuous f} {e: ι → H (univ: Set Y)}
lemma Over.union (hb: ∀ i,pureH (w i) (e i))
    (hu: IsOpen U) (hw: IsOpen W) (a: Over d w h e U) (c: Over d w h e W):
    Over d w h e (U ∪ W):=by
  intro O ho k
  have m: MV O (O ∩ U) (O ∩ W) (O ∩ U ∩ (O ∩ W)):=
    ⟨ho.inter hu,ho.inter hw,by rw [← inter_union_distrib_left,inter_eq_self_of_subset_left k],rfl⟩
  have n: MV (f ⁻¹' O) (f ⁻¹' (O ∩ U)) (f ⁻¹' (O ∩ W)) (f ⁻¹' (O ∩ U ∩ (O ∩ W))):=
    ⟨m.u.preimage h,m.w.preimage h,by rw [← preimage_union,m.union],rfl⟩
  apply m.hb_union n (Arrow.pre h ho) (Arrow.pre h m.u) (Arrow.pre h m.w)
    (Arrow.pre h m.t) (w:=w) (b:=fun i ↦ res (ho.preimage h) (subset_univ _) (e i))
    (fun i ↦ (hb i).act (incH (ho.preimage h) (subset_univ _)))
  · simpa only [res_comp] using a _ m.u inter_subset_right
  · simpa only [res_comp] using c _ m.w inter_subset_right
  · simpa only [res_comp] using a _ m.t (m.tu.trans inter_subset_right)
lemma hb_cover {α: Type} (hb: ∀ i,pureH (w i) (e i)) (V: α → Set X)
    (ho: ∀ i,IsOpen (V i)) (ha: ∀ i,Over d w h e (V i))
    (s: Finset α) (hs: univ ⊆ ⋃ i ∈ s,V i): HB d w (Arrow.all h) e:=by
  classical
  have a: Over d w h e (⋃ i ∈ s,V i):=by
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
      intro U hu k
      obtain rfl:=Set.eq_empty_of_subset_empty k
      intro p hp y hy
      refine ⟨fun _ ↦ 0,⟨fun i ↦ .inr rfl,?_⟩,fun x _ ↦ funext fun i ↦ H_empty (x i)⟩
      simp only [exH,map_zero,zero_mul,Finset.sum_const_zero]
      exact (H_empty y).symm
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (ha i).union hb (ho i) (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j) ih
  have g:=a univ isOpen_univ hs
  change HB d w (Arrow.all h) (fun i ↦ res isOpen_univ Subset.rfl (e i)) at g
  simpa only [res_refl] using g
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A U W T: Set Y} {O: Set X} {B: Set Z} {p q r: ℕ}
variable {f: Y → X} {hf: Arrow A O f}
lemma Arrow.onSet (hf: Arrow A O f) (hu: IsOpen U) (i: U ⊆ A):
    Arrow U O f:=⟨hu,hf.cont.mono i,hf.maps.mono_left i⟩
lemma res_act (hf: Arrow A O f) (hu: IsOpen U) (i: U ⊆ A) (x: H O):
    res hu i (act hf x) = act (hf.onSet hu i) x:=act_comp _ _ _
lemma pureH.sub {x y: H O} (hx: pureH p x) (hy: pureH p y): pureH p (x-y):=by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))
lemma pureH.pre (hf: Arrow A O f) (h: Surjective (MO362233Gauss.act hf)) {x: H A}
    (hx: pureH p x): ∃ y,pureH p y ∧ MO362233Gauss.act hf y = x:=by
  obtain ⟨z,rfl⟩:=h x
  exact ⟨_,projH_pure p z,by rw [act_proj,hx.proj,if_pos rfl]⟩
lemma Grade.mul_act {x: H O} {z: H A} (hx: Grade r p x)
    (hz: pureH r z) (hf: Arrow A O f): pureH p (z * act hf x):=by
  rcases hx with ⟨q,e,h⟩|rfl
  · exact hz.mul (h.act hf) (by omega)
  · rw [map_zero,mul_zero]; exact pure_zero _ _
structure PairH (r: ℕ) (hf: Arrow A O f) (z: H A): Prop where
  pure: pureH r z
  span: ∀ ⦃p⦄ ⦃y: H A⦄,pureH p y →
    ∃ x b,pureH p x ∧ Grade r p b ∧ act hf x + z * act hf b = y
  ind: ∀ ⦃p⦄ ⦃x b: H O⦄,pureH p x → Grade r p b →
    act hf x + z * act hf b = 0 → x = 0 ∧ b = 0
variable {z: H A}
lemma PairH.inj (h: PairH r hf z) {x: H O} (hx: pureH p x) (he: act hf x = 0):
    x = 0:=(h.ind hx (b:=0) (.inr rfl) (by simp [he])).1
lemma PairH.lift {g: Z → Y} (hg: Arrow B A g) (he: Bijective (act hg))
    (h: PairH r hf z): PairH r (hf.comp hg) (act hg z) where
  pure:=h.pure.act hg
  span p y hy:=by
    obtain ⟨a,ha,rfl⟩:=hy.pre hg he.2
    obtain ⟨x,b,hx,hb,rfl⟩:=h.span ha
    exact ⟨x,b,hx,hb,by rw [map_add,map_mul,act_comp,act_comp]⟩
  ind p x b hx hb e:=h.ind hx hb (he.1 (by rw [map_add,map_mul,act_comp,act_comp,e,map_zero]))
lemma PairH.change {g: Y → X} (hg: Arrow A O g) (he: EqOn f g A)
    (h: PairH r hf z): PairH r hg z:=by
  have e: act hf = act hg:=AlgHom.ext fun _ ↦ act_congr hf hg he _
  exact ⟨h.pure,fun p y hy ↦ by rw [← e]; exact h.span hy,
    fun p x b hx hb h0 ↦ h.ind hx hb (by rw [e]; exact h0)⟩
variable [CompletelyNormalSpace Y]
structure Attach (r: ℕ) (hf: Arrow A O f) (m: MV A U W T) (z: H T): Prop where
  inter: PairH r (hf.onSet m.t m.toO) z
  right: Bijective (act (hf.onSet m.w m.wo))
  left: ∀ ⦃p⦄ ⦃y: H U⦄,pureH p y →
    ∃ x,pureH p x ∧ act (hf.onSet m.t m.toO) x = res m.t m.tu y
namespace Attach
variable {m: MV A U W T} {u: H T} (h: Attach r hf m u)
include h
lemma unique {x: H O} (hx: Grade (r+1) p x) (e: m.D u * act hf x = 0): x = 0:=by
  rcases hx with ⟨q,e',hx⟩ | hx
  · rw [← m.D_mul,res_act] at e
    have hu:=h.inter.pure.mul (hx.act (hf.onSet m.t m.toO)) rfl
    obtain ⟨a,b,ha,hb,g⟩:=m.to_D hu e
    obtain ⟨a',ha',ea⟩:=h.left ha
    obtain ⟨b',hb',rfl⟩:=hb.pre _ h.right.2
    rw [res_act,← ea,← map_sub] at g
    exact (h.inter.ind (hb'.sub ha') (.inl ⟨q,by omega,hx⟩)
      (by rw [← g,← map_add]; simp)).2
  · exact hx
lemma kernel {y: H A} (hy: pureH p y) (hu: res m.u m.uo y = 0):
    ∃ b,Grade (r+1) p b ∧ m.D u * act hf b = y:=by
  obtain ⟨a,ha,ea⟩:=(hy.act (incH m.w m.wo)).pre _ h.right.2
  change _ = res m.w m.wo y at ea
  have hw: res m.w m.wo y = 0:=by
    have e:=congrArg (res m.t m.tw) ea
    rw [res_act,res_comp,← res_comp m.u m.t m.uo m.tu,hu,map_zero] at e
    rw [← ea,h.inter.inj ha e,map_zero]
  cases p with
  | zero => exact ⟨0,.inr rfl,by rw [map_zero,mul_zero,m.zero_0 hy hu hw]⟩
  | succ p =>
    obtain ⟨v,hv,rfl⟩:=m.from_D hy hu hw
    obtain ⟨x,b,hx,hb,rfl⟩:=h.inter.span hv
    have e: m.D (act (hf.onSet m.t m.toO) x) = 0:=by
      simpa only [res_act,map_zero,sub_zero] using m.D_zero (act (hf.onSet m.u m.uo) x) 0
    refine ⟨b,?_,by rw [map_add,e,zero_add,← m.D_mul,res_act]⟩
    rcases hb with ⟨q,e,hq⟩|h0
    · exact .inl ⟨q,by omega,hq⟩
    · exact .inr h0
lemma pair (hl: Bijective (act (hf.onSet m.u m.uo))): PairH (r+1) hf (m.D u) where
  pure:=m.D_pure h.inter.pure
  span p y hy:=by
    obtain ⟨x,hx,ex⟩:=(hy.act (incH m.u m.uo)).pre _ hl.2
    obtain ⟨b,hb,eb⟩:=h.kernel (hy.sub (hx.act hf)) (by rw [map_sub,res_act,ex]; exact sub_self _)
    exact ⟨x,b,hx,hb,by rw [eb,add_sub_cancel]⟩
  ind p x b hx hb e:=by
    have eq:=congrArg (res m.u m.uo) e
    rw [map_add,res_act,map_mul,(m.zero_D u).1,zero_mul,add_zero,map_zero] at eq
    obtain rfl:=hl.1 (eq.trans (map_zero _).symm)
    rw [map_zero,zero_add] at e
    exact ⟨rfl,h.unique hb e⟩
end Attach
lemma PairH.suspend (m: MV A U W T)
    (hu: Bijective (act (hf.onSet m.u m.uo))) (hw: Bijective (act (hf.onSet m.w m.wo)))
    {u: H T} (h: PairH r (hf.onSet m.t m.toO) u): PairH (r+1) hf (m.D u):=by
  refine Attach.pair ⟨h,hw,?_⟩ hu
  intro p y hy
  obtain ⟨x,hx,rfl⟩:=hy.pre _ hu.2
  exact ⟨x,hx,(res_act _ _ _ _).symm⟩
lemma PairH.disjoint (m: MV A U W (∅: Set Y))
    (hu: Bijective (act (hf.onSet m.u m.uo))) (hw: Bijective (act (hf.onSet m.w m.wo))):
    ∃ v,PairH 0 hf v ∧ res m.u m.uo v = 0 ∧ res m.w m.wo v = 1:=by
  obtain ⟨v,hv,ev,ev'⟩:=m.match_res (pure_zero U 0) (pure_one W)
    (by rw [H_empty (res _ _ _),H_empty (res _ _ (1: H W))])
  refine ⟨v,⟨hv,?_,?_⟩,ev,ev'⟩
  · intro p y hy
    obtain ⟨x,hx,ex⟩:=(hy.act (incH m.u m.uo)).pre _ hu.2
    obtain ⟨t,ht,et⟩:=(hy.act (incH m.w m.wo)).pre _ hw.2
    have hg: Grade 0 p (t-x):=.inl ⟨p,rfl,ht.sub hx⟩
    refine ⟨x,t-x,hx,hg,sub_eq_zero.mp ?_⟩
    have h1: res m.u m.uo (act hf x + v * act hf (t-x) - y) = 0:=by
      rw [map_sub,map_add,map_mul,ev,zero_mul,add_zero,res_act,ex]; exact sub_self _
    have h2: res m.w m.wo (act hf x + v * act hf (t-x) - y) = 0:=by
      rw [map_sub,map_add,map_mul,ev',one_mul,← map_add,← map_add,add_sub_cancel,res_act,et]
      exact sub_self _
    have h:=((hx.act hf).add (hg.mul_act hv hf)).sub hy
    cases p with
    | zero => exact m.zero_0 h h1 h2
    | succ p =>
      obtain ⟨a,_,e⟩:=m.from_D h h1 h2
      rw [H_empty a,map_zero] at e
      exact e.symm
  · intro p x b hx hb e
    have eq:=congrArg (res m.u m.uo) e
    rw [map_add,map_mul,ev,zero_mul,add_zero,res_act,map_zero] at eq
    obtain rfl:=hu.1 (eq.trans (map_zero _).symm)
    apply And.intro rfl
    have eg:=congrArg (res m.w m.wo) e
    rw [map_add,map_mul,ev',one_mul,res_act,res_act,map_zero,map_zero,zero_add] at eg
    exact hw.1 (eg.trans (map_zero _).symm)
def IsoH (d: ℕ) (hf: Arrow A O f):=
  ∀ ⦃p⦄,p ≤ d → ∀ ⦃y⦄,pureH p y → ∃! x,pureH p x ∧ act hf x = y
lemma PairH.low {d: ℕ} (h: PairH r hf z) (e: d < r): IsoH d hf:=by
  intro p hp y hy
  obtain ⟨x,b,hx,hb,rfl⟩:=h.span hy
  rcases hb with ⟨_,_,_⟩|rfl
  · omega
  rw [map_zero,mul_zero,add_zero]
  exact ⟨x,⟨hx,rfl⟩,fun t ht ↦ sub_eq_zero.mp
    (h.inj (ht.1.sub hx) (by rw [map_sub,ht.2,sub_self]))⟩
lemma IsoH.comp {d: ℕ} {g: Z → Y} {hg: Arrow B A g}
    (h: IsoH d hf) (k: IsoH d hg): IsoH d (hf.comp hg):=by
  intro p hp y hy
  obtain ⟨u,⟨hu,eu⟩,ku⟩:=k hp hy
  obtain ⟨x,⟨hx,ex⟩,kx⟩:=h hp hu
  exact ⟨x,⟨hx,by rw [← act_comp hf hg,ex,eu]⟩,fun t ht ↦
    kx _ ⟨ht.1,ku _ ⟨ht.1.act hf,by rw [act_comp,ht.2]⟩⟩⟩
lemma IsoH.hb {d: ℕ} (h: IsoH d hf): HB d (fun _: Unit ↦ 0) hf (fun _ ↦ 1):=by
  intro p hp y hy
  obtain ⟨x,⟨hx,ex⟩,kx⟩:=h hp hy
  refine ⟨fun _ ↦ x,⟨fun _ ↦ .inl ⟨p,rfl,hx⟩,by simp [exH,ex]⟩,?_⟩
  rintro t ⟨ht,et⟩
  funext i
  cases i
  exact kx _ ⟨(ht ()).of_le (Nat.zero_le _),by simpa [exH] using et⟩
lemma isoH_of_hb {d: ℕ} (h: HB d (fun _: Unit ↦ 0) hf (fun _ ↦ 1)): IsoH d hf:=by
  intro p hp y hy
  obtain ⟨x,⟨hx,ex⟩,kx⟩:=h hp hy
  refine ⟨x (),⟨(hx ()).of_le (Nat.zero_le _),by simpa [exH] using ex⟩,?_⟩
  rintro t ⟨ht,et⟩
  exact congrFun (kx (fun _ ↦ t) ⟨fun _ ↦ .inl ⟨p,rfl,ht⟩,by simp [exH,et]⟩) ()
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O: Set X} {A U W T: Set Y} {B: Set Z} {r: ℕ}
lemma firstH (ho: IsOpen O) (ha: IsOpen A): Arrow (O ×ˢ A) O Prod.fst:=
  ⟨ho.prod ha,continuous_fst.continuousOn,fun _ hx ↦ hx.1⟩
lemma secondH (ho: IsOpen O) (ha: IsOpen A): Arrow (O ×ˢ A) A Prod.snd:=
  ⟨ho.prod ha,continuous_snd.continuousOn,fun _ hx ↦ hx.2⟩
lemma MV.prod (m: MV A U W T) (ho: IsOpen O):
    MV (O ×ˢ A) (O ×ˢ U) (O ×ˢ W) (O ×ˢ T):=
  ⟨ho.prod m.u,ho.prod m.w,by rw [← prod_union,m.union],by rw [← prod_inter,m.inter]⟩
lemma Arrow.prod {f: Y → Z} (hf: Arrow A B f) (ho: IsOpen O):
    Arrow (O ×ˢ A) (O ×ˢ B) (fun x ↦ (x.1,f x.2)):=
  ⟨ho.prod hf.src,continuous_fst.continuousOn.prodMk (hf.cont.comp
    continuous_snd.continuousOn fun _ hx ↦ hx.2),fun _ hx ↦ ⟨hx.1,hf.maps hx.2⟩⟩
lemma act_retract {f: X → Y} {g: Y → X} (hf: Arrow O A f) (hg: Arrow A O g)
    (e: EqOn (f ∘ g) id A) (F: X × ℝ → X) (hF: ContinuousOn F (O ×ˢ univ))
    (hO: ∀ x ∈ O,∀ t,F (x,t) ∈ O)
    (h0: ∀ x ∈ O,F (x,0) = g (f x)) (h1: ∀ x ∈ O,F (x,1) = x):
    Bijective (act hf):=
  ⟨LeftInverse.injective (g:=act hg) (fun x ↦ by rw [act_comp,act_id _ e]),
    RightInverse.surjective (g:=act hg) (fun x ↦ by
      rw [act_comp,act_hom _ (incH hf.src Subset.rfl) F hF hO h0 h1,act_id _ (fun _ _ ↦ rfl)])⟩
lemma prod_star {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C: Set V} {v: V} (ho: IsOpen O) (hc: IsOpen C) (hv: v ∈ C)
    (h: StarConvex ℝ v C): Bijective (act (firstH ho hc)):=by
  let t:=fun x: ℝ ↦ min (max 0 x) 1
  have ht: Continuous t:=by unfold t; fun_prop
  have g: Arrow O (O ×ˢ C) (fun x ↦ (x,v)):=
    ⟨ho,continuousOn_id.prodMk continuousOn_const,fun x hx ↦ ⟨hx,hv⟩⟩
  apply act_retract _ g (fun _ _ ↦ rfl)
    (fun p ↦ (p.1.1,(1 - t p.2) • v + t p.2 • p.1.2)) (by fun_prop)
  · intro x hx s
    exact ⟨hx.1,h hx.2 (sub_nonneg.mpr (min_le_right _ _))
      (le_min (le_max_left _ _) zero_le_one) (sub_add_cancel _ _)⟩
  · simp [t]
  · simp [t]
def SphereH (r: ℕ) (ha: IsOpen A) (z: H A): Prop:=
  pureH r z ∧ ∀ {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X}
    (ho: IsOpen O),PairH r (firstH ho ha) (act (secondH ho ha) z)
lemma SphereH.lift {ha: IsOpen A} {hb: IsOpen B} {z: H B} {f: Y → Z}
    (hf: Arrow A B f) (h: SphereH r hb z)
    (g: ∀ {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X}
      (ho: IsOpen O),Bijective (act (hf.prod ho))):
    SphereH r ha (act hf z):=by
  refine ⟨h.1.act hf,?_⟩
  intro X _ _ O ho
  have e:=(h.2 ho).lift _ (g ho)
  rw [act_comp] at e ⊢
  exact e
def punct (V: Type) [Zero V]: Set V:={x | x ≠ 0}
lemma punct_open (V: Type) [Zero V] [TopologicalSpace V] [T1Space V]: IsOpen (punct V):=
  isClosed_singleton.isOpen_compl
lemma line_sph: ∃ z,SphereH 0 (punct_open ℝ) z:=by
  have m: MV (punct ℝ) (Iio 0) (Ioi 0) ∅:=
    ⟨isOpen_Iio,isOpen_Ioi,by ext x; exact not_iff_not.mp (by simp [punct]),by ext x; simp; grind⟩
  obtain ⟨v,hv,h1,h2⟩:=m.match_res (pure_zero _ 0) (pure_one _)
    (by rw [H_empty (res _ _ _),H_empty (res _ _ (1: H (Ioi (0:ℝ))))])
  refine ⟨v,hv,?_⟩
  intro X _ _ O ho
  have n: MV (O ×ˢ punct ℝ) (O ×ˢ Iio 0) (O ×ˢ Ioi 0) ∅:=by
    simpa using m.prod ho
  have h3:=prod_star ho m.u (show (-1:ℝ) ∈ Iio 0 by simp)
    ((convex_Iio (0:ℝ)).starConvex (by simp))
  have h4:=prod_star ho m.w (show (1:ℝ) ∈ Ioi 0 by simp)
    ((convex_Ioi (0:ℝ)).starConvex (by simp))
  obtain ⟨w,hw,hw1,hw2⟩:=PairH.disjoint (hf:=firstH ho m.o) n h3 h4
  have e: act (secondH ho m.o) v = w:=by
    apply sub_eq_zero.mp
    apply n.zero_0 ((hv.act _).sub hw.pure)
    · rw [map_sub,hw1,res_act]
      exact sub_eq_zero.mpr ((act_comp (incH m.u m.uo) (secondH ho m.u) v).symm.trans
        (by unfold res at h1; rw [h1,map_zero]))
    · rw [map_sub,hw2,res_act]
      exact sub_eq_zero.mpr ((act_comp (incH m.w m.wo) (secondH ho m.w) v).symm.trans
        (by unfold res at h2; rw [h2,map_one]))
  rw [e]
  exact hw
variable {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def beam (V: Type) [Zero V] (a: ℝ): Set (ℝ × V):={x | 0 < a * x.1 ∨ x.2 ≠ 0}
lemma beam_star {a: ℝ} (h: a ≠ 0):
    (a,(0:V)) ∈ beam V a ∧ StarConvex ℝ (a,0) (beam V a):=by
  have ha:=mul_self_pos.mpr h
  refine ⟨.inl ha,?_⟩
  intro x hx s t hs ht he
  rcases eq_or_ne t 0 with e|e
  · have: s = 1:=by linarith
    simp [this,e,beam,ha]
  rcases hx with hx | hx
  · left
    change 0 < a * (s*a+t*x.1)
    have h1:=mul_nonneg hs ha.le
    have h2:=mul_pos (lt_of_le_of_ne ht (Ne.symm e)) hx
    linarith
  · right
    simpa using smul_ne_zero e hx
lemma beam_cover (V: Type) [NormedAddCommGroup V] [NormedSpace ℝ V]:
    MV (punct (ℝ × V)) (beam V 1) (beam V (-1)) (univ ×ˢ punct V):=by
  have ho (a: ℝ): IsOpen (beam V a):=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
      ((punct_open V).preimage continuous_snd)
  refine ⟨ho _,ho _,?_,?_⟩
  · ext ⟨x,y⟩
    simp [beam,punct,Prod.mk_eq_zero]
    grind
  · ext ⟨x,y⟩
    simp [beam,punct]
    grind
lemma sphere_succ {z: H (punct V)} (h: SphereH r (punct_open V) z):
    ∃ u,SphereH (r+1) (punct_open (ℝ × V)) u:=by
  have m:=beam_cover V
  have g: Arrow ((univ: Set ℝ) ×ˢ punct V) (punct V) Prod.snd:=secondH isOpen_univ (punct_open V)
  have e: SphereH r m.t (act g z):=by
    apply SphereH.lift g h
    intro X _ _ O ho
    have j: Arrow (O ×ˢ punct V) (O ×ˢ (univ ×ˢ punct V: Set (ℝ × V)))
        (fun x ↦ (x.1,0,x.2)):=⟨ho.prod (punct_open V),by fun_prop,
          fun x hx ↦ ⟨hx.1,trivial,hx.2⟩⟩
    apply act_retract _ j (fun _ _ ↦ rfl)
      (fun x ↦ (x.1.1,x.2 * x.1.2.1,x.1.2.2)) (by fun_prop)
    · exact fun _ hx _ ↦ ⟨hx.1,trivial,hx.2.2⟩
    · simp
    · simp
  refine ⟨m.D (act g z),m.D_pure e.1,?_⟩
  intro X _ _ O ho
  have n:=m.prod ho
  rw [← n.natural m _ (secondH ho m.u) (secondH ho m.w) (secondH ho m.t)]
  apply PairH.suspend n _ _ (e.2 ho)
  · exact prod_star ho m.u (beam_star one_ne_zero).1 (beam_star one_ne_zero).2
  · exact prod_star ho m.w (beam_star (neg_ne_zero.mpr one_ne_zero)).1
      (beam_star (neg_ne_zero.mpr one_ne_zero)).2
lemma sphere_step [FiniteDimensional ℝ V] (hd: Module.finrank ℝ V = r+1)
     {U: Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      (h: Module.finrank ℝ U = r+1) (s: ∃ z,SphereH r (punct_open U) z):
      ∃ z,SphereH r (punct_open V) z:=by
    obtain ⟨z,hz⟩:=s
    let e:=ContinuousLinearEquiv.ofFinrankEq (hd.trans h.symm)
    have f: Arrow (punct V) (punct U) e:=
      ⟨punct_open _,e.continuous.continuousOn,fun _ hx ↦ (map_ne_zero_iff _ e.injective).mpr hx⟩
    have g: Arrow (punct U) (punct V) e.symm:=
      ⟨punct_open _,e.symm.continuous.continuousOn,
        fun _ hx ↦ (map_ne_zero_iff _ e.symm.injective).mpr hx⟩
    refine ⟨_,SphereH.lift f hz ?_⟩
    intro X _ _ O ho
    apply act_equiv _ (g.prod ho)
    · intro x hx; simp
    · intro x hx; simp
lemma sphere_dim [FiniteDimensional ℝ V] (hd: Module.finrank ℝ V = r+1):
    ∃ z,SphereH r (punct_open V) z:=by
  induction r generalizing V with
  | zero => exact sphere_step hd (by simp) line_sph
  | succ r ih =>
    obtain ⟨z,hz⟩:=ih (V:=E (r+1)) (by simp [E])
    exact sphere_step hd (U:=ℝ × E (r+1)) (by simp [Module.finrank_prod,E]; omega)
      (sphere_succ (V:=E (r+1)) hz)
lemma product_equiv {f: Y → Z} {g: Z → Y} (hf: Arrow A B f) (hg: Arrow B A g)
    (e: EqOn (g ∘ f) id A) (k: EqOn (f ∘ g) id B) (ho: IsOpen O):
    Bijective (act (hf.prod ho)):=by
  apply act_equiv _ (hg.prod ho)
  · exact fun _ hx ↦ Prod.ext rfl (e hx.2)
  · exact fun _ hx ↦ Prod.ext rfl (k hx.2)
lemma SphereH.equiv {ha: IsOpen A} {hb: IsOpen B} {z: H B} {f: Y → Z} {g: Z → Y}
    (hf: Arrow A B f) (hg: Arrow B A g) (e: EqOn (g ∘ f) id A)
    (k: EqOn (f ∘ g) id B) (h: SphereH r hb z): SphereH r ha (act hf z):=
  h.lift hf (fun ho ↦ product_equiv hf hg e k ho)
lemma prod_punct_iso [TopologicalSpace.MetrizableSpace X] [FiniteDimensional ℝ V]
    (ho: IsOpen O) (hd: r+1 < Module.finrank ℝ V):
    IsoH r (firstH ho (punct_open V)):=by
  obtain ⟨z,h⟩:=sphere_dim (V:=V) (r:=Module.finrank ℝ V-1) (by omega)
  exact (h.2 ho).low (by omega)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Small
open Complex
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U: Set X} {N: Set Y} {x: X} {a b: X × X → ℂ} {v w: X → ℂ}
def curv (a: X × X → ℂ) (p: X × X × X):=a (p.2.1,p.2.2) / a (p.1,p.2.2) * a (p.1,p.2.1)
def arcC (a: X × X → ℂ): Cochain X 1:=
  fun s ↦ (log (a (s (vtx 0),s (vtx 1)))).im
def curlC (a: X × X → ℂ): Cochain X 2:=
  fun s ↦ (log (curv a (s (vtx 0),s (vtx 1),s (vtx 2)))).im
def Twist (x: X) (a: X × X → ℂ):=Tendsto (curv a) (𝓝 (x,x,x)) (𝓝 1)
def Flat (O: Set X) (a: X × X → ℂ):=∀ x ∈ O,Twist x a
def Gauge (x: X) (a: X × X → ℂ) (v: X → ℂ):=
  (∀ᶠ y in 𝓝 x,v y ≠ 0) ∧ Tendsto (fun y: X × X ↦ a y * v y.1 / v y.2) (𝓝 (x,x)) (𝓝 1)
def adjust (a: X × X → ℂ) (v: X → ℂ) (y: X × X):=a y * v y.1 / v y.2
def curl (O: Set X) (a: X × X → ℂ): H O:=cls O (curlC a)
lemma box2 {P: X × X → Prop} (h: ∀ᶠ y in 𝓝 (x,x),P y):
    ∃ S,IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S,∀ z ∈ S,P (y,z):=by
  obtain ⟨U,hU,V,hV,k⟩:=mem_nhds_prod_iff.mp h
  exact ⟨_,isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hU hV),
    fun _ hy _ hz ↦ k ⟨(interior_subset hy).1,(interior_subset hz).2⟩⟩
lemma box3 {P: X × X × X → Prop} (h: ∀ᶠ y in 𝓝 (x,x,x),P y):
    ∃ S,IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S,∀ z ∈ S,∀ w ∈ S,P (y,z,w):=by
  obtain ⟨U,hU,V,hV,k⟩:=mem_nhds_prod_iff.mp h
  obtain ⟨S,hS,hx,l⟩:=box2 (P:=fun y ↦ y ∈ V) hV
  exact ⟨_,isOpen_interior.inter hS,⟨mem_interior_iff_mem_nhds.mpr hU,hx⟩,
    fun _ hy _ hz _ hw ↦ k ⟨interior_subset hy.1,l _ hz.2 _ hw.2⟩⟩
lemma near_log {A: Type} {l: Filter A} {f: A → ℂ} (h: Tendsto f l (𝓝 1)):
    Tendsto (fun y ↦ log (f y)) l (𝓝 0):=log_one ▸ h.clog one_mem_slitPlane
lemma log_eq_near {A: Type} {l: Filter A} {f: A → ℂ} (h: Tendsto f l (𝓝 0)):
    ∀ᶠ y in l,log (exp (f y)) = f y:=by
  have e: Tendsto (fun y ↦ (f y).im) l (𝓝 0):=continuous_im.continuousAt.tendsto.comp h
  filter_upwards [e.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with y hy using log_exp hy.1 hy.2.le
lemma log_mul_near {A: Type} {l: Filter A} {f g: A → ℂ} (h: Tendsto f l (𝓝 1))
    (k: Tendsto g l (𝓝 1)): ∀ᶠ y in l,log (f y * g y) = log (f y) + log (g y):=by
  have hn:=(near_log h).add (near_log k)
  rw [add_zero] at hn
  filter_upwards [log_eq_near hn,h.eventually_ne one_ne_zero,k.eventually_ne one_ne_zero]
    with y hy hf hg
  rwa [exp_add,exp_log hf,exp_log hg] at hy
lemma arc_delta (a: X × X → ℂ) (s: Simplex X 2):
    δ (arcC a) s = (log (a (s (vtx 1),s (vtx 2)))).im -
      (log (a (s (vtx 0),s (vtx 2)))).im + (log (a (s (vtx 0),s (vtx 1)))).im:=by
  rw [δ_apply,Fin.sum_univ_three]
  simp only [arcC,comp_apply]
  simp only [vtx,stdSimplex.map_vertex]
  norm_num
  rw [← sub_eq_add_neg]
  rfl
lemma around_curv (h: Tendsto a (𝓝 (x,x)) (𝓝 1)):
    Twist x a ∧ Van (curlC a - δ (arcC a)) x:=by
  have ha: Tendsto (fun p: X × X × X ↦ a (p.2.1,p.2.2)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp continuous_snd.continuousAt
  have hb: Tendsto (fun p: X × X × X ↦ a (p.1,p.2.2)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp (continuous_fst.prodMk continuous_snd.snd).continuousAt
  have hc: Tendsto (fun p: X × X × X ↦ a (p.1,p.2.1)) (𝓝 (x,x,x)) (𝓝 1):=
    h.comp (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have e:=(ha.div hb one_ne_zero).mul hc
  rw [div_one,one_mul] at e
  have f:=((near_log ha).sub (near_log hb)).add (near_log hc)
  rw [sub_zero,add_zero] at f
  obtain ⟨S,hS,hx,k⟩:=box3 ((log_eq_near f).and ((ha.eventually_ne one_ne_zero).and
    ((hb.eventually_ne one_ne_zero).and (hc.eventually_ne one_ne_zero))))
  refine ⟨e,S,hS,hx,fun s _ hs ↦ ?_⟩
  obtain ⟨eq,h1,h2,h3⟩:=k _ (hs (vtx 0)) _ (hs (vtx 1)) _ (hs (vtx 2))
  rw [exp_add,exp_sub,exp_log h1,exp_log h2,exp_log h3] at eq
  rw [Pi.sub_apply,sub_eq_zero,arc_delta]
  exact congrArg Complex.im eq
lemma Gauge.eq (h: Gauge x a v):
    curv (adjust a v) =ᶠ[𝓝 (x,x,x)] curv a:=by
  filter_upwards [continuous_fst.continuousAt.eventually h.1,
    continuous_snd.fst.continuousAt.eventually h.1,
    continuous_snd.snd.continuousAt.eventually h.1] with p h1 h2 h3
  simp only [curv,adjust,div_eq_mul_inv,mul_inv_rev,inv_inv]
  change v p.1 ≠ 0 at h1
  change v p.2.1 ≠ 0 at h2
  change v p.2.2 ≠ 0 at h3
  field_simp
lemma Gauge.twist (h: Gauge x a v): Twist x a:=
  ((around_curv (a:=adjust a v) h.2).1: Tendsto _ _ _).congr' h.eq
lemma Gauge.van (h: Gauge x a v): Van (curlC a - δ (arcC (adjust a v))) x:=by
  obtain ⟨S,hS,hx,k⟩:=box3 h.eq
  obtain ⟨T,hT,hy,l⟩:=(around_curv (a:=adjust a v) h.2).2
  refine ⟨S ∩ T,hS.inter hT,⟨hx,hy⟩,fun s hs ht ↦ ?_⟩
  have e:=l s hs fun t ↦ (ht t).2
  simp only [Pi.sub_apply,curlC] at e ⊢
  rw [← k _ (ht _).1 _ (ht _).1 _ (ht _).1]
  exact e
lemma Flat.cyc (h: Flat O a): δ (curlC a) ∈ V O:=by
  intro x hx
  have h0:=h x hx
  have h1:=h0.comp (show Tendsto (fun p: X × X × X ↦ (p.1,p.1,p.2.2))
    (𝓝 (x,x,x)) (𝓝 (x,x,x)) from
      (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd.snd)).continuousAt)
  obtain ⟨S,hS,he,k⟩:=box3 ((h0.eventually_ne one_ne_zero).and (h1.eventually_ne one_ne_zero))
  have ne (y z: X) (hy: y ∈ S) (hz: z ∈ S): a (y,z) ≠ 0:=by
    have e:=(k y hy y hy z hz).1
    intro hn
    simp [curv,hn] at e
  have hn: ∀ᶠ y in 𝓝 x,a (x,y) ≠ 0:=
    (hS.eventually_mem he).mono fun y hy ↦ ne _ _ he hy
  have hg: Gauge x a (fun y ↦ a (x,y)):=by
    refine ⟨hn,?_⟩
    have hd: Tendsto (fun p: X × X ↦ (x,p)) (𝓝 (x,x)) (𝓝 (x,x,x)):=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (h0.comp hd).congr' (Eventually.of_forall fun p ↦ by
      simp only [comp_apply,curv,div_eq_mul_inv]; ring)
  have e:=V_δ (V_pt.mpr hg.van)
  rw [map_sub,δδ,sub_zero] at e
  exact V_pt.mp e
lemma Flat.pure (h: Flat O a): pureH 2 (curl O a):=⟨_,h.cyc,rfl⟩
lemma Flat.mul (h: Flat O a) (k: Flat O b): Flat O (a*b):=by
  intro x hx
  have e:=(h x hx).mul (k x hx)
  rw [one_mul] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.mul_apply,curv,div_eq_mul_inv,mul_inv_rev]; ring)
lemma curl_mul (h: Flat O a) (k: Flat O b): curl O (a*b) = curl O a + curl O b:=by
  unfold curl
  rw [← map_add]
  apply cls_eq
  refine V_le_Ex _ _ _ fun x hx ↦ ?_
  obtain ⟨S,hS,he,l⟩:=box3 (log_mul_near (h x hx) (k x hx))
  refine ⟨S,hS,he,fun s _ hs ↦ ?_⟩
  have e:=l _ (hs (vtx 0)) _ (hs (vtx 1)) _ (hs (vtx 2))
  rw [Pi.sub_apply,sub_eq_zero,Pi.add_apply,curlC,curlC,curlC,← Complex.add_im,← e]
  congr 2
  simp only [Pi.mul_apply,curv,div_eq_mul_inv,mul_inv_rev]; ring
lemma curl_zero (h: ∀ x ∈ O,Gauge x a v): curl O a = 0:=by
  exact cls_zero (Ex_open.mpr ⟨arcC (adjust a v),fun x hx ↦ (h x hx).van⟩)
set_option maxHeartbeats 800000 in
lemma Flat.act {f: X → Y} {c: Y × Y → ℂ} (h: Flat N c) (hf: Arrow O N f):
    Flat O (c ∘ Prod.map f f):=by
  intro x hx
  have k:=hf.cont.continuousAt (hf.src.mem_nhds hx)
  have d: Tendsto (fun p: X × X × X ↦ (f p.1,f p.2.1,f p.2.2)) (𝓝 (x,x,x))
      (𝓝 (f x,f x,f x)):=
    have h1: Tendsto (fun p: X × X × X ↦ p.1) (𝓝 (x,x,x)) (𝓝 x):=continuous_fst.continuousAt
    have h2: Tendsto (fun p: X × X × X ↦ p.2.1) (𝓝 (x,x,x)) (𝓝 x):=
      continuous_snd.fst.continuousAt
    have h3: Tendsto (fun p: X × X × X ↦ p.2.2) (𝓝 (x,x,x)) (𝓝 x):=
      continuous_snd.snd.continuousAt
    (k.tendsto.comp h1).prodMk_nhds ((k.tendsto.comp h2).prodMk_nhds (k.tendsto.comp h3))
  have e: Tendsto (curv c) (𝓝 (f x,f x,f x)) (𝓝 1):=h _ (hf.maps hx)
  have z: curv (c ∘ Prod.map f f) =
      curv c ∘ (fun p: X × X × X ↦ (f p.1,f p.2.1,f p.2.2)):=rfl
  unfold Twist
  rw [z]
  exact e.comp d
lemma act_curl {f: X → Y} {c: Y × Y → ℂ} (h: Flat N c) (hf: Arrow O N f):
    act hf (curl N c) = curl O (c ∘ Prod.map f f):=act_cls hf h.cyc
lemma Gauge.mul (h: Gauge x a v) (k: Gauge x b w): Gauge x (a*b) (v*w):=by
  refine ⟨(h.1.and k.1).mono fun y hy ↦ mul_ne_zero hy.1 hy.2,?_⟩
  have e:=h.2.mul k.2
  rw [one_mul] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]; ring)
lemma Gauge.div (h: Gauge x a v) (k: Gauge x b w): Gauge x (a/b) (v/w):=by
  refine ⟨(h.1.and k.1).mono fun y hy ↦ div_ne_zero hy.1 hy.2,?_⟩
  have e:=h.2.div k.2 one_ne_zero
  rw [div_one] at e
  exact e.congr' (Eventually.of_forall fun p ↦ by
    simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring)
lemma curl_compare (ha: Flat O a) (hb: Flat O b) (h: ∀ x ∈ O,Gauge x (a/b) v):
    curl O a = curl O b:=by
  have hd: Flat O (a/b):=fun x hx ↦ (h x hx).twist
  have e: curl O a = curl O (a/b*b):=by
    apply cls_eq
    refine V_le_Ex _ _ _ fun x hx ↦ ?_
    obtain ⟨S,hS,he,l⟩:=box3 ((hb x hx).eventually_ne one_ne_zero)
    have ne (y z: X) (hy: y ∈ S) (hz: z ∈ S): b (y,z) ≠ 0:=by
      have t:=l y hy y hy z hz
      intro hn
      simp [curv,hn] at t
    refine ⟨S,hS,he,fun s _ hs ↦ ?_⟩
    simp only [Pi.sub_apply,curlC,curv,Pi.mul_apply,Pi.div_apply,
      div_mul_cancel₀ _ (ne _ _ (hs _) (hs _)),sub_self]
  rw [e,curl_mul hd hb,curl_zero h,zero_add]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Small Complex
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y] {O: Set X} {A: Set Y}
variable {p q: ℕ} {x: H O}
def phaseArc:=arcC fun y: ℂ × ℂ ↦ y.2 / y.1
lemma phase_cyc: δ phaseArc ∈ V (punct ℂ):=by
  intro x hx
  change x ≠ 0 at hx
  have h: Tendsto (fun y: ℂ × ℂ ↦ y.2 / y.1) (𝓝 (x,x)) (𝓝 1):=
    (div_self hx) ▸ continuous_snd.continuousAt.tendsto.div continuous_fst.continuousAt hx
  obtain ⟨U,hU,hxU,k⟩:=(around_curv h).2
  refine ⟨_,hU.inter (punct_open ℂ),⟨hxU,hx⟩,fun s hs ht ↦ ?_⟩
  have e:=k s hs fun t ↦ (ht t).1
  rw [Pi.sub_apply,sub_eq_zero] at e
  rw [phaseArc,← e,curlC,curv]
  have hn (t): s t ≠ 0:=(ht t).2
  rw [show s (vtx 2) / s (vtx 1) / (s (vtx 2) / s (vtx 0)) * (s (vtx 1) / s (vtx 0)) = 1 by
    field_simp [hn],log_one,zero_im]
def winding: H (punct ℂ):=cls _ phaseArc
lemma value_eq {a: Cochain X 0} (ha: a ∈ V O) {x: X} (hx: x ∈ O):
    a (fun _ ↦ x) = 0:=by
  obtain ⟨_,_,e,g⟩:=ha x hx
  exact g _ continuous_const (fun _ ↦ e)
lemma diff_eval (v: X → ℝ) (s: Simplex X 1):
    δ (fun u: Simplex X 0 ↦ v (u (vtx 0))) s = v (s (vtx 1)) - v (s (vtx 0)):=by
  rw [δ_apply,Fin.sum_univ_two]
  simp only [comp_apply,vtx,stdSimplex.map_vertex]
  norm_num
  rw [← sub_eq_add_neg]
lemma winding_ne: winding ≠ 0:=by
  intro h
  obtain ⟨b,hb⟩:=Ex_open.mp ((cls_zero_iff phase_cyc).mp h)
  let f:=fun x: E 1 ↦ exp (x 0 * I)
  have hf: Continuous f:=by unfold f; fun_prop
  let c: Cochain (E 1) 0:=fun u ↦ u (vtx 0) 0
  have ht: pull f phaseArc - δ c ∈ V univ:=by
    intro x _
    have hg: Tendsto (fun y: E 1 × E 1 ↦ (y.2 0: ℂ) * I - y.1 0 * I)
        (𝓝 (x,x)) (𝓝 0):=by
      simpa using (show Continuous (fun y: E 1 × E 1 ↦ (y.2 0: ℂ) * I - y.1 0 * I)
        by fun_prop).continuousAt (x:=(x,x)) |>.tendsto
    obtain ⟨S,hS,he,k⟩:=box2 (log_eq_near hg)
    refine ⟨_,hS,he,fun s _ hs ↦ ?_⟩
    rw [Pi.sub_apply,sub_eq_zero]
    change (log (f (s (vtx 1)) / f (s (vtx 0)))).im = _
    rw [diff_eval (fun u: E 1 ↦ u 0),show f (s (vtx 1)) / f (s (vtx 0)) =
        exp ((s (vtx 1) 0: ℂ)*I - s (vtx 0) 0 * I) by rw [exp_sub],
      k _ (hs _) _ (hs _)]
    simp
  have hs: pull f (phaseArc - δ b) ∈ V univ:=
    V_sub (V_pull hb isOpen_univ hf.continuousOn) fun _ hx ↦ ⟨hx,exp_ne_zero _⟩
  have he:=sub_mem ht hs
  rw [map_sub (pull f),sub_sub_sub_cancel_left,← δ_pull,← map_sub] at he
  have eq:=value_eq (O:=univ) (a:=_ - _) (contr (Cy_open.mpr he))
    (x:=fun _ ↦ 2 * Real.pi) trivial
  change b (fun _ ↦ exp (↑(2 * Real.pi) * I)) - 2 * Real.pi -
    (b (fun _ ↦ exp (↑(0:ℝ) * I)) - 0) = 0 at eq
  simp [exp_two_pi_mul_I] at eq
lemma H_ne {x: X} (hx: x ∈ O): (1: H O) ≠ 0:=by
  intro h
  exact one_ne_zero (value_eq ((cls_zero_iff one_cy).mp h) hx)
lemma H_pt_zero {x: H (univ: Set Unit)} (hx: pureH (p+1) x): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  have h: a = (fun _ ↦ a (fun _ ↦ ())):=
    funext fun s ↦ congrArg a (Subsingleton.elim _ _)
  rw [h] at ha ⊢
  exact cls_zero (const_Ex () _ (Cy_open.mpr ha))
lemma H_pt_scalar {x: H (univ: Set Unit)} (hx: pureH 0 x): ∃ r: ℝ,x = r • 1:=by
  obtain ⟨a,ha,rfl⟩:=hx
  refine ⟨a (fun _ ↦ ()),?_⟩
  change _ = _ • cls _ one
  rw [← map_smul]
  congr 1
  funext s
  simp [one,show s = (fun _ ↦ ()) from Subsingleton.elim _ _]
lemma SphereH.pt {ha: IsOpen A} {z: H A} (hz: SphereH p ha z):
    PairH p (show Arrow A (univ: Set Unit) (fun _ ↦ ()) from
      ⟨ha,continuousOn_const,fun _ _ ↦ trivial⟩) z:=by
  have h: Arrow A (univ ×ˢ A: Set (Unit × Y)) (fun y ↦ ((),y)):=
    ⟨ha,by fun_prop,fun _ hx ↦ ⟨trivial,hx⟩⟩
  have e:=secondH (isOpen_univ (X:=Unit)) ha
  have k:=(hz.2 isOpen_univ).lift h (act_equiv h e (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  rw [act_comp,act_id _ (fun _ _ ↦ rfl)] at k
  exact k
lemma SphereH.span {ha: IsOpen A} {z a: H A} (hz: SphereH (p+1) ha z)
    (h: pureH (q+1) a):
    (q ≠ p → a = 0) ∧ ∃ r: ℝ,a = r • z:=by
  obtain ⟨x,b,hx,hb,rfl⟩:=hz.pt.span h
  rw [H_pt_zero hx,map_zero,zero_add]
  rcases hb with ⟨k,e,hk⟩|rfl
  · cases k with
    | zero =>
      obtain ⟨r,rfl⟩:=H_pt_scalar hk
      exact ⟨fun hn ↦ by omega,r,by rw [map_smul,map_one,mul_smul_comm,mul_one]⟩
    | succ k => rw [H_pt_zero hk,map_zero,mul_zero]; exact ⟨fun _ ↦ rfl,0,by simp⟩
  · rw [map_zero,mul_zero]; exact ⟨fun _ ↦ rfl,0,by simp⟩
lemma Grade.smul {p q: ℕ} (h: Grade p q x) (r: ℝ): Grade p q (r • x):=by
  rcases h with ⟨k,e,hk⟩|rfl
  · exact .inl ⟨k,e,hk.smul r⟩
  · exact .inr (smul_zero _)
lemma SphereH.scale {ha: IsOpen A} {z: H A} (hz: SphereH p ha z) {r: ℝ} (hr: r ≠ 0):
    SphereH p ha (r • z):=by
  refine ⟨hz.1.smul _,?_⟩
  intro X _ _ O ho
  have h:=hz.2 ho
  rw [map_smul]
  refine ⟨h.pure.smul _,?_,?_⟩
  · intro n y hy
    obtain ⟨x,b,hx,hb,rfl⟩:=h.span hy
    exact ⟨x,r⁻¹ • b,hx,hb.smul _,by
      rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hr]⟩
  · intro n x b hx hb he
    have k:=h.ind hx (hb.smul r) (by rwa [map_smul,mul_smul_comm,← smul_mul_assoc])
    exact ⟨k.1,(smul_eq_zero.mp k.2).resolve_left hr⟩
lemma SphereH.other {ha: IsOpen A} {z a: H A} (hz: SphereH (p+1) ha z)
    (h: pureH (p+1) a) (e: a ≠ 0): SphereH (p+1) ha a:=by
  obtain ⟨r,rfl⟩:=(hz.span h).2
  exact hz.scale (fun hr ↦ e (by rw [hr,zero_smul]))
lemma winding_sphere: SphereH 1 (punct_open ℂ) winding:=by
  obtain ⟨z,hz⟩:=sphere_dim (V:=ℂ) (r:=1) Complex.finrank_real_complex
  exact hz.other ⟨_,phase_cyc,rfl⟩ winding_ne
lemma phase_act {f: X → ℂ} (h: Arrow O (punct ℂ) f):
    act h winding = cls O (arcC fun y ↦ f y.2 / f y.1):=act_cls h phase_cyc
lemma gauge_sub {v w: X → ℂ} {a: X × X → ℂ}
    (hv: ∀ x ∈ O,Gauge x a v) (hw: ∀ x ∈ O,Gauge x a w)
    (h: Arrow O (punct ℂ) (w/v)):
    cls O (arcC (adjust a v) - arcC (adjust a w)) = act h winding:=by
  rw [phase_act]
  apply cls_eq
  refine V_le_Ex _ _ _ fun x hx ↦ ?_
  have ht:=h.cont.continuousAt (h.src.mem_nhds hx)
  have hn: (w/v) x ≠ 0:=h.maps hx
  have hm:=(ht.tendsto.comp (continuous_snd.continuousAt (x:=(x,x)))).div
    (ht.tendsto.comp continuous_fst.continuousAt) hn
  rw [div_self hn] at hm
  obtain ⟨S,hS,he,k⟩:=box2 ((log_mul_near (hw x hx).2 hm).and
    ((continuous_fst.continuousAt.eventually (hw x hx).1).and
    ((continuous_snd.continuousAt.eventually (hw x hx).1).and
    ((continuous_fst.continuousAt.eventually (hv x hx).1).and
    (continuous_snd.continuousAt.eventually (hv x hx).1)))))
  refine ⟨_,hS,he,fun s _ hs ↦ ?_⟩
  obtain ⟨eq,h1,h2,h3,h4⟩:=k _ (hs (vtx 0)) _ (hs (vtx 1))
  simp only [comp_apply,Pi.div_apply] at eq h1 h2 h3 h4
  simp only [Pi.sub_apply,arcC,adjust,Pi.div_apply]
  have e:=congrArg Complex.im eq
  rw [add_im] at e
  rw [show a (s (vtx 0),s (vtx 1)) * v (s (vtx 0)) / v (s (vtx 1)) =
    a (s (vtx 0),s (vtx 1)) * w (s (vtx 0)) / w (s (vtx 1)) *
      (w (s (vtx 1)) / v (s (vtx 1)) / (w (s (vtx 0)) / v (s (vtx 0)))) by field_simp,
    e,add_sub_cancel_left,sub_self]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O U W T: Set X} {A B C E: Set Y} {p: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
abbrev Trio (X Y: Type) (p: ℕ):=Cochain X p × Cochain X (p+1) × Cochain Y p
def germ3 (O: Set X) (A: Set Y) (p: ℕ): Submodule ℝ (Trio X Y p):=
  (V O).prod ((V O).prod (V A))
def d3 (f: Y → X) (e: Cochain X 2) (z: Cochain Y 1) (p: ℕ):
    Trio X Y p →ₗ[ℝ] Trio X Y (p+1) where
  toFun t:=(-δ t.1,δ t.2.1 + cu (p+2) e t.1,
    pull f t.2.1 + cu (p+1) z (pull f t.1) - δ t.2.2)
  map_add' a b:=by simp; constructor <;> abel <;> trivial
  map_smul' r a:=by simp [smul_neg,smul_add,smul_sub]
def d0 (f: Y → X): Cochain X 0 →ₗ[ℝ] Trio X Y 0 where
  toFun a:=(0,δ a,pull f a)
  map_add' a b:=by simp
  map_smul' r a:=by simp
structure Dta (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1): Prop where
  arr: Arrow A O f
  cy: δ e ∈ V O
  prim: δ z - pull f e ∈ V A
lemma Arrow.van (h: Arrow A O f) {a: Cochain X p} (ha: a ∈ V O):
    pull f a ∈ V A:=
  V_sub (V_pull ha h.src h.cont) fun _ hx ↦ ⟨hx,h.maps hx⟩
lemma Arrow.d0 {a: Cochain X 0} (h: Arrow A O f) (ha: a ∈ V O):
    d0 f a ∈ germ3 O A 0:=⟨zero_mem _,V_δ ha,h.van ha⟩
lemma Arrow.d3 {t: Trio X Y p} (h: Arrow A O f) (ht: t ∈ germ3 O A p):
    d3 f e z p t ∈ germ3 O A (p+1):=
  ⟨neg_mem (V_δ ht.1),add_mem (V_δ ht.2.1) (V_cur _ ht.1),
    sub_mem (add_mem (h.van ht.2.1) (V_cur _ (h.van ht.1))) (V_δ ht.2.2)⟩
lemma Dta.sq (h: Dta O A f e z) (t: Trio X Y p):
    d3 f e z _ (d3 f e z p t) ∈ germ3 O A (p+2):=by
  change (-δ (-δ t.1),δ (δ t.2.1 + cu (p+2) e t.1) + cu (p+3) e (-δ t.1),
    pull f (δ t.2.1 + cu (p+2) e t.1) + cu (p+2) z (pull f (-δ t.1)) -
      δ (pull f t.2.1 + cu (p+1) z (pull f t.1) - δ t.2.2)) ∈ _
  rw [map_neg,δδ,neg_zero,neg_zero,map_add δ,δδ,zero_add,δ_cu (by omega) e]
  simp only [even_two.neg_one_pow,one_smul,map_neg,add_neg_cancel_right,map_add,map_sub,δδ,
    sub_zero,δ_cu (show p+1 = 1+p by omega) z,pow_one,neg_smul,δ_pull,pull_cu]
  refine ⟨zero_mem _,V_cul h.cy _,?_⟩
  have hz:=V_cul (n:=p+2) h.prim (pull f t.1)
  rw [map_sub,LinearMap.sub_apply] at hz
  dsimp only
  apply (show ∀ a b: Cochain Y (p+2),a = b → b ∈ V A → a ∈ V A from
    fun a b h ↦ h.symm ▸ id) _ _ _ (neg_mem hz)
  abel
lemma d3_d0 (a: Cochain X 0): d3 f e z _ (d0 f a) = 0:=by
  simp [d3,d0,δδ,δ_pull]
structure ConeExact (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1): Prop extends Dta O A f e z where
  init: ∀ a,d0 f a ∈ germ3 O A 0 → a ∈ V O
  start: ∀ t,d3 f e z 0 t ∈ germ3 O A 1 → ∃ a,t - d0 f a ∈ germ3 O A 0
  step: ∀ {p} t,d3 f e z (p+1) t ∈ germ3 O A (p+2) →
    ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1)
lemma mono3 (h: U ⊆ O) (k: B ⊆ A) {t: Trio X Y p} (ht: t ∈ germ3 O A p):
    t ∈ germ3 U B p:=
  ⟨V_mono h ht.1,V_mono h ht.2.1,V_mono k ht.2.2⟩
lemma MV.van3 (m: MV O U W T) (n: MV A B C E) {t: Trio X Y p}
    (hu: t ∈ germ3 U B p) (hw: t ∈ germ3 W C p): t ∈ germ3 O A p:=
  ⟨m.van hu.1 hw.1,m.van hu.2.1 hw.2.1,n.van hu.2.2 hw.2.2⟩
lemma ConeExact.extend (h: ConeExact T E f e z) (h': Dta O A f e z)
    {t: Trio X Y p} (ht: d3 f e z p t ∈ germ3 T E (p+1)):
    ∃ s,d3 f e z p s ∈ germ3 O A (p+1) ∧ t - s ∈ germ3 T E p:=by
  cases p with
  | zero =>
    obtain ⟨a,ha⟩:=h.start _ ht
    exact ⟨_,by rw [d3_d0]; exact zero_mem _,ha⟩
  | succ p =>
    obtain ⟨a,ha⟩:=h.step _ ht
    exact ⟨_,h'.sq a,ha⟩
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
lemma MV.glue3 (m: MV O U W T) (n: MV A B C E) {t s: Trio X Y p}
    (h: t - s ∈ germ3 T E p):
    ∃ b,b - t ∈ germ3 U B p ∧ b - s ∈ germ3 W C p:=by
  obtain ⟨a,ha,ka⟩:=m.glue (a:=t.1) (b:=s.1) h.1
  obtain ⟨b,hb,kb⟩:=m.glue (a:=t.2.1) (b:=s.2.1) h.2.1
  obtain ⟨c,hc,kc⟩:=n.glue (a:=t.2.2) (b:=s.2.2) h.2.2
  exact ⟨(a,b,c),⟨ha,hb,hc⟩,ka,kb,kc⟩
lemma ConeExact.union (m: MV O U W T) (n: MV A B C E) (d: Dta O A f e z)
    (h: ConeExact U B f e z) (k: ConeExact W C f e z) (l: ConeExact T E f e z):
    ConeExact O A f e z:=by
  refine ⟨d,fun a ha ↦ m.van (h.init a (mono3 m.uo n.uo ha))
    (k.init a (mono3 m.wo n.wo ha)),?_,?_⟩
  · intro t ht
    obtain ⟨a,ha⟩:=h.start t (mono3 m.uo n.uo ht)
    obtain ⟨b,hb⟩:=k.start t (mono3 m.wo n.wo ht)
    have he:=sub_mem (mono3 m.tw n.tw hb) (mono3 m.tu n.tu ha)
    rw [sub_sub_sub_cancel_left,← map_sub] at he
    obtain ⟨c,hc,kc⟩:=m.glue (l.init _ he)
    refine ⟨c,m.van3 n ?_ ?_⟩
    · have g:=sub_mem ha (h.arr.d0 hc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
    · have g:=sub_mem hb (k.arr.d0 kc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
  · intro p t ht
    obtain ⟨a,ha⟩:=h.step t (mono3 m.uo n.uo ht)
    obtain ⟨b,hb⟩:=k.step t (mono3 m.wo n.wo ht)
    have he:=sub_mem (mono3 m.tw n.tw hb) (mono3 m.tu n.tu ha)
    rw [sub_sub_sub_cancel_left,← map_sub] at he
    obtain ⟨u,hu,ku⟩:=l.extend d he
    rw [sub_right_comm] at ku
    obtain ⟨c,hc,kc⟩:=m.glue3 n ku
    refine ⟨c,m.van3 n ?_ ?_⟩
    · have g:=sub_mem ha (sub_mem (h.arr.d3 (e:=e) (z:=z) hc) (mono3 m.uo n.uo hu))
      rw [map_sub,map_sub] at g
      convert g using 1
      abel
    · have g:=sub_mem hb (k.arr.d3 (e:=e) (z:=z) kc)
      rwa [map_sub,sub_sub_sub_cancel_right] at g
lemma Arrow.part (h: Arrow A O f) (hu: IsOpen U):
    Arrow (A ∩ f ⁻¹' U) U f:=
  ⟨h.cont.isOpen_inter_preimage h.src hu,h.cont.mono inter_subset_left,fun _ hx ↦ hx.2⟩
lemma Dta.part (h: Dta O A f e z) (hu: IsOpen U) (huo: U ⊆ O):
    Dta U (A ∩ f ⁻¹' U) f e z:=
  ⟨h.arr.part hu,V_mono huo h.cy,V_mono inter_subset_left h.prim⟩
lemma ConeExact.cover {ι: Type} (d: Dta O A f e z) (ho: IsOpen O) (s: Finset ι)
    (F: ι → Set X) (op: ∀ i,IsOpen (F i)) (cov: O ⊆ ⋃ i ∈ s,F i)
    (good: ∀ i ∈ s,∀ U,IsOpen U → U ⊆ O → U ⊆ F i → ConeExact U (A ∩ f ⁻¹' U) f e z):
    ConeExact O A f e z:=by
  classical
  suffices aux: ∀ U,IsOpen U → U ⊆ O → U ⊆ ⋃ i ∈ s,F i →
      ConeExact U (A ∩ f ⁻¹' U) f e z by
    have e:=aux O ho Subset.rfl cov
    rwa [inter_eq_self_of_subset_left (show A ⊆ f ⁻¹' O from d.arr.maps)] at e
  clear cov
  induction s using Finset.induction_on with
  | empty =>
    intro U hu huo hc
    simp at hc
    subst U
    simp only [preimage_empty,inter_empty]
    have van {p} (t: Trio X Y p): t ∈ germ3 ∅ ∅ p:=
      ⟨fun x hx ↦ hx.elim,fun x hx ↦ hx.elim,fun x hx ↦ hx.elim⟩
    exact ⟨⟨⟨isOpen_empty,continuousOn_empty f,mapsTo_empty _ _⟩,fun x hx ↦ hx.elim,
      fun x hx ↦ hx.elim⟩,fun a _ x hx ↦ hx.elim,fun t _ ↦ ⟨0,van _⟩,fun t _ ↦ ⟨0,van _⟩⟩
  | @insert i s _ ih =>
    intro U hu huo hc
    let W:=U ∩ ⋃ j ∈ s,F j
    have hw: IsOpen W:=hu.inter (isOpen_biUnion fun j _ ↦ op j)
    have hk: W ⊆ O:=inter_subset_left.trans huo
    have m: MV U (U ∩ F i) W (W ∩ F i):=by
      simp only [Finset.set_biUnion_insert] at hc
      refine ⟨hu.inter (op i),hw,?_,?_⟩ <;> unfold W <;> grind
    have n: MV (A ∩ f ⁻¹' U) (A ∩ f ⁻¹' (U ∩ F i)) (A ∩ f ⁻¹' W)
        (A ∩ f ⁻¹' (W ∩ F i)):=
      ⟨(d.arr.part m.u).src,(d.arr.part hw).src,by rw [← inter_union_distrib_left,
        ← preimage_union,m.union],by rw [inter_inter_inter_comm,inter_self,← preimage_inter,m.inter]⟩
    have g:=good i (Finset.mem_insert_self i s)
    exact ConeExact.union m n (d.part hu huo) (g _ m.u (m.uo.trans huo) inter_subset_right)
      (ih (fun j hj ↦ good j (Finset.mem_insert_of_mem hj)) W hw hk inter_subset_right)
      (g _ m.t (m.toO.trans huo) inter_subset_right)
lemma ConeExact.ker1 (h: ConeExact O A f e z) {x: H O}
    (hx: pureH 1 x) (he: act h.arr x = 0): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  obtain ⟨c,hc⟩:=Ex_open.mp he
  obtain ⟨b,hb⟩:=h.start (0,a,c) ⟨by simp [d3],by simpa [d3] using ha,
    by simpa [d3] using hc⟩
  exact cls_zero (Ex_open.mpr ⟨b,hb.2.1⟩)
lemma ConeExact.ker (h: ConeExact O A f e z) {x: H O}
    (hx: pureH (p+2) x) (he: act h.arr x = 0):
    ∃ y,pureH p y ∧ x = cls O e * y:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  obtain ⟨c,hc⟩:=Ex_open.mp he
  obtain ⟨⟨b,v,w⟩,hb⟩:=h.step (p:=p) (0,a,c) ⟨by simp [d3],by simpa [d3] using ha,
    by simpa [d3] using hc⟩
  have hy: δ b ∈ V O:=by simpa [d3] using hb.1
  refine ⟨_,⟨b,hy,rfl⟩,?_⟩
  rw [cls_mul (r:=p+2) (by omega) h.cy hy]
  apply cls_eq
  exact Ex_open.mpr ⟨v,by rw [sub_sub,add_comm _ (δ v)]; exact hb.2.1⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O: Set X} {A: Set Y} {p: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X} {v: Cochain X 1}
structure TrivDta (O: Set X) (A: Set Y) (f: Y → X) (e: Cochain X 2)
    (z: Cochain Y 1) (v: Cochain X 1): Prop extends Dta O A f e z where
  hv: δ v - e ∈ V O
  hp: PairH 1 arr (cls A (z - pull f v))
lemma TrivDta.vcy (d: TrivDta O A f e z v): δ (z - pull f v) ∈ V A:=by
  have h:=sub_mem d.prim (d.arr.van d.hv)
  rwa [map_sub,sub_sub_sub_cancel_right,← δ_pull,← map_sub] at h
lemma TrivDta.ex (d: TrivDta O A f e z v)
    {b: Cochain X p} {a: Cochain X (p+1)} {c: Cochain Y p}
    (ht: d3 f e z p (b,a,c) ∈ germ3 O A (p+1)):
    b ∈ Ex O univ p ∧ a + cu (p+1) v b ∈ Ex O univ (p+1):=by
  have hb: δ b ∈ V O:=neg_mem_iff.mp ht.1
  have ha: δ a + cu (p+2) e b ∈ V O:=ht.2.1
  have hc: pull f a + cu (p+1) z (pull f b) - δ c ∈ V A:=ht.2.2
  have h: δ (a + cu (p+1) v b) ∈ V O:=by
    rw [map_add,δ_cu (by omega),pow_one,neg_smul,one_smul]
    have g:=V_cul (n:=p+2) d.hv b
    rw [map_sub,LinearMap.sub_apply] at g
    convert sub_mem (add_mem ha g) (V_cur (n:=p+2) v hb) using 1
    abel
  have hi:=d.hp.ind (show pureH (p+1) _ from ⟨_,h,rfl⟩) (b:=cls O b) (.inl ⟨p,rfl,b,hb,rfl⟩)
  have k:=hi (by
    rw [act_cls _ h,act_cls _ hb,cls_mul (r:=p+1) (by omega) d.vcy (d.arr.cyc hb),← map_add]
    apply cls_zero
    apply Ex_open.mpr
    simp only [map_add,pull_cu,map_sub,LinearMap.sub_apply]
    refine ⟨c,?_⟩
    convert hc using 1
    abel)
  exact ⟨(cls_zero_iff hb).mp k.2,(cls_zero_iff h).mp k.1⟩
lemma TrivDta.trim (d: TrivDta O A f e z v)
    (u: Cochain X p) (w: Cochain X (p+1)) (c: Cochain Y p):
    (-δ u,δ w + cu (p+2) v (δ u),
      pull f w + cu (p+1) (z - pull f v) (pull f u) - δ c) -
      d3 f e z p (u,w - cu (p+1) v u,c) ∈ germ3 O A (p+1):=by
  refine ⟨by simp [d3],?_,?_⟩
  · simp only [d3,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_sub,Prod.fst_sub,map_sub,
      δ_cu (show p+1=1+p by omega),pow_one,neg_smul,one_smul]
    have g:=V_cul (n:=p+2) d.hv u
    rw [map_sub,LinearMap.sub_apply] at g
    convert g using 1
    abel <;> rfl
  · simp only [d3,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_sub,map_sub,pull_cu,LinearMap.sub_apply]
    convert (zero_mem (V A: Submodule ℝ (Cochain Y (p+1)))) using 1
    abel <;> rfl
lemma TrivDta.step (d: TrivDta O A f e z v)
    (t: Trio X Y (p+1)) (ht: d3 f e z (p+1) t ∈ germ3 O A (p+2)):
    ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1):=by
  obtain ⟨b,a,c⟩:=t
  obtain ⟨hb,ha⟩:=d.ex ht
  obtain ⟨u,hu⟩:=Ex_open.mp hb
  obtain ⟨w,hw⟩:=Ex_open.mp ha
  let s:=(-u,w - cu (p+1) v (-u),(0: Cochain Y p))
  suffices aux: ∀ t: Trio X Y (p+1),d3 f e z _ t ∈ germ3 O A (p+2) →
      t.1 ∈ V O → t.2.1 ∈ V O → ∃ s,t - d3 f e z p s ∈ germ3 O A (p+1) by
    have g:=sub_mem ht (d.sq s)
    rw [← map_sub] at g
    have k:=d.trim (-u) w 0
    have h₁: b - -δ (-u) ∈ V O:=by simpa using hu
    have h₂: a - (δ w + cu (p+2) v (δ (-u))) ∈ V O:=by
      rw [map_neg,map_neg]
      have l:=V_cur (n:=p+2) v hu
      rw [map_sub] at l
      convert sub_mem hw l using 1
      abel
    obtain ⟨r,hr⟩:=aux _ g (by
      have h:=add_mem h₁ (show -δ (-u) - (d3 f e z p s).1 ∈ V O from k.1)
      rwa [sub_add_sub_cancel] at h) (by
      have h:=add_mem h₂ (show δ w + cu (p+2) v (δ (-u)) - (d3 f e z p s).2.1 ∈ V O from k.2.1)
      rwa [sub_add_sub_cancel] at h)
    exact ⟨s+r,by rwa [map_add,← sub_sub]⟩
  rintro ⟨b,a,c⟩ h hb ha
  have hc: δ c ∈ V A:=by
    have g:=sub_mem (add_mem (d.arr.van ha) (V_cur (n:=p+2) z (d.arr.van hb)))
      (show pull f a + cu (p+2) z (pull f b) - δ c ∈ V A from h.2.2)
    rwa [sub_sub_cancel] at g
  obtain ⟨_,y,⟨w,hw,rfl⟩,hy,he⟩:=d.hp.span (show pureH (p+1) _ from ⟨c,hc,rfl⟩)
  obtain ⟨u,hu,rfl⟩: pureH p y:=hy.of_le (by omega)
  rw [act_cls _ hw,act_cls _ hu,cls_mul (r:=p+1) (by omega) d.vcy (d.arr.cyc hu),
    ← map_add,← sub_eq_zero,← map_sub] at he
  have hh:=add_mem (d.arr.cyc hw) (cu_cy (r:=p+1) (by omega) d.vcy (d.arr.cyc hu))
  obtain ⟨r,hr⟩:=Ex_open.mp ((cls_zero_iff (by rw [map_sub,map_add]; exact sub_mem hh hc)).mp he)
  refine ⟨(u,w - cu (p+1) v u,r),?_⟩
  apply (show ∀ t x y: Trio X Y (p+1),x-y ∈ germ3 O A (p+1) →
    t-x ∈ germ3 O A (p+1) → t-y ∈ germ3 O A (p+1) from
      fun t x y h k ↦ by simpa using add_mem k h) _ _ _ (d.trim u w r)
  refine ⟨sub_mem hb (neg_mem hu),sub_mem ha (add_mem hw (V_cur v hu)),?_⟩
  change c - (_ - δ r) ∈ V A
  convert neg_mem hr using 1
  abel
lemma TrivDta.exact (d: TrivDta O A f e z v): ConeExact O A f e z:=by
  refine ⟨d.toDta,?_,?_,fun t ht ↦ d.step t ht⟩
  · intro a ha
    have hc: δ a ∈ V O:=ha.2.1
    apply (cls_zero_iff hc).mp
    apply d.hp.inj ⟨_,hc,rfl⟩
    rw [act_cls _ hc]
    exact cls_zero (p:=0) ha.2.2
  rintro ⟨b,a,c⟩ ht
  obtain ⟨hb,ha⟩:=d.ex ht
  change b ∈ V O at hb
  obtain ⟨w,hw⟩:=Ex_open.mp ha
  have ha': a - δ w ∈ V O:=by
    convert sub_mem hw (V_cur (n:=1) v hb) using 1
    abel
  have hc: δ (c - pull f w) ∈ V A:=by
    rw [map_sub,δ_pull]
    have k: pull f a + cu 1 z (pull f b) - δ c ∈ V A:=ht.2.2
    have g:=d.arr.van ha'
    rw [map_sub] at g
    convert sub_mem (add_mem g (V_cur (n:=1) z (d.arr.van hb))) k using 1
    abel
  obtain ⟨_,y,⟨u,hu,rfl⟩,hy,he⟩:=d.hp.span (show pureH 0 _ from ⟨_,hc,rfl⟩)
  have h: y = 0:=by rcases hy with ⟨q,h,_⟩|h; omega; exact h
  rw [h,map_zero,mul_zero,add_zero,act_cls _ hu,eq_comm,← sub_eq_zero,← map_sub] at he
  have e:=(cls_zero_iff (by rw [map_sub]; exact sub_mem hc (d.arr.cyc hu))).mp he
  refine ⟨w+u,by simpa [d0] using hb,?_,?_⟩
  · change a - δ (w+u) ∈ V O
    rw [map_add,← sub_sub]
    exact sub_mem ha' hu
  · change c - pull f (w+u) ∈ V A
    rw [map_add,← sub_sub]
    exact e
lemma ConeExact.inj_mul (h: ConeExact O A f e z)
    (sur: ∀ x: H A,pureH (p+1) x → ∃ y,pureH (p+1) y ∧ act h.arr y = x)
    {x: H O} (hx: pureH p x) (he: cls O e * x = 0): x = 0:=by
  obtain ⟨b,hb,rfl⟩:=hx
  rw [cls_mul (r:=p+2) (by omega) h.cy hb,cls_zero_iff (cu_cy (by omega) h.cy hb)] at he
  obtain ⟨a,ha⟩:=Ex_open.mp he
  let c:=cu (p+1) z (pull f b) - pull f a
  have hc: δ c ∈ V A:=by
    unfold c
    rw [map_sub,δ_cu (by omega),pow_one,neg_smul,one_smul,δ_pull,δ_pull]
    have k:=h.arr.van ha
    rw [map_sub,pull_cu] at k
    have l:=V_cul (n:=p+2) h.prim (pull f b)
    rw [map_sub,LinearMap.sub_apply] at l
    convert sub_mem (add_mem l k) (V_cur (n:=p+2) z (h.arr.van hb)) using 1
    abel
  obtain ⟨_,⟨w,hw,rfl⟩,ew⟩:=sur _ ⟨c,hc,rfl⟩
  rw [act_cls _ hw,eq_comm,← sub_eq_zero,← map_sub] at ew
  obtain ⟨r,hr⟩:=Ex_open.mp ((cls_zero_iff (by
    rw [map_sub]; exact sub_mem hc (h.arr.cyc hw))).mp ew)
  have t: d3 f e z p (b,-a-w,r) ∈ germ3 O A (p+1):=by
    refine ⟨neg_mem hb,?_,?_⟩
    · change δ (-a-w) + cu (p+2) e b ∈ V O
      rw [map_sub,map_neg]
      convert sub_mem ha hw using 1
      abel
    · change pull f (-a-w) + cu (p+1) z (pull f b) - δ r ∈ V A
      rw [map_sub,map_neg]
      unfold c at hr
      convert hr using 1
      abel
  apply cls_zero
  cases p with
  | zero =>
    obtain ⟨s,hs⟩:=h.start _ t
    change b ∈ V O
    simpa [d0] using hs.1
  | succ p =>
    obtain ⟨s,hs⟩:=h.step _ t
    exact Ex_open.mpr ⟨-s.1,by rw [map_neg]; exact hs.1⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {O: Set X} {A: Set Y} {p q r: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
def Flow (f: Y → X) (e: Cochain X 2) (z: Cochain Y 1) (p: ℕ)
    (x: H O) (y: H A):=
  ∃ (b: Cochain X p) (a: Cochain X (p+1)),δ b ∈ V O ∧ δ a + cu (p+2) e b ∈ V O ∧
    cls O b = x ∧ cls A (pull f a + cu (p+1) z (pull f b)) = y
variable {x x': H O} {y y': H A}
lemma Dta.closed (d: Dta O A f e z) {b: Cochain X p} {a: Cochain X (p+1)}
    (hb: δ b ∈ V O) (ha: δ a + cu (p+2) e b ∈ V O):
    δ (pull f a + cu (p+1) z (pull f b)) ∈ V A:=by
  rw [map_add,δ_pull,δ_cu (by omega),pow_one,neg_smul,one_smul,δ_pull]
  have k:=d.arr.van ha
  rw [map_add,pull_cu] at k
  have l:=V_cul (n:=p+2) d.prim (pull f b)
  rw [map_sub,LinearMap.sub_apply] at l
  convert sub_mem (add_mem k l) (V_cur (n:=p+2) z (d.arr.van hb)) using 1
  abel
lemma Flow.pure (h: Flow f e z p x y) (d: Dta O A f e z):
    pureH p x ∧ pureH (p+1) y:=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  exact ⟨⟨b,hb,rfl⟩,⟨_,d.closed hb ha,rfl⟩⟩
lemma Flow.zero (h: Flow f e z p x y) (d: Dta O A f e z): cls O e * x = 0:=by
  obtain ⟨b,a,hb,ha,rfl,_⟩:=h
  rw [cls_mul (r:=p+2) (by omega) d.cy hb]
  exact cls_zero (Ex_open.mpr ⟨-a,by rwa [map_neg,sub_neg_eq_add,add_comm _ (δ a)]⟩)
lemma Flow.exists_of_zero (d: Dta O A f e z) (hx: pureH p x) (he: cls O e * x = 0):
    ∃ y: H A,Flow f e z p x y:=by
  obtain ⟨b,hb,rfl⟩:=hx
  rw [cls_mul (r:=p+2) (by omega) d.cy hb,cls_zero_iff (cu_cy (by omega) d.cy hb)] at he
  obtain ⟨a,ha⟩:=Ex_open.mp he
  exact ⟨_,b,-a,hb,by rwa [map_neg,add_comm (-δ a),← sub_eq_add_neg],rfl,rfl⟩
lemma Flow.base (d: Dta O A f e z) (hx: pureH (p+1) x):
    Flow f e z p (0: H O) (act d.arr x):=by
  obtain ⟨a,ha,rfl⟩:=hx
  exact ⟨0,a,by simp,by simpa using ha,map_zero _,by simp [act_cls d.arr ha]⟩
lemma Flow.add (h: Flow f e z p x y) (k: Flow f e z p x' y'):
    Flow f e z p (x+x') (y+y'):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  obtain ⟨u,v,hu,hv,rfl,rfl⟩:=k
  refine ⟨b+u,a+v,by rw [map_add]; exact add_mem hb hu,?_,map_add _ _ _,?_⟩
  · rw [map_add,map_add,add_add_add_comm]
    exact add_mem ha hv
  simp only [map_add]
  abel
lemma Flow.neg (h: Flow f e z p x y): Flow f e z p (-x) (-y):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  exact ⟨-b,-a,by rw [map_neg]; exact neg_mem hb,
    by rw [map_neg,map_neg,← neg_add]; exact neg_mem ha,map_neg _ _,
    by rw [map_neg,map_neg,map_neg,← neg_add,map_neg]⟩
lemma Flow.unique0 (h: Flow f e z p x (0: H A)) (d: ConeExact O A f e z):
    x = 0:=by
  obtain ⟨b,a,hb,ha,rfl,he⟩:=h
  obtain ⟨c,hc⟩:=Ex_open.mp ((cls_zero_iff (d.closed hb ha)).mp he)
  have t: d3 f e z p (b,a,c) ∈ germ3 O A (p+1):=⟨neg_mem hb,ha,hc⟩
  apply cls_zero
  cases p with
  | zero =>
    obtain ⟨s,hs⟩:=d.start _ t
    change b ∈ V O
    simpa [d0] using hs.1
  | succ p =>
    obtain ⟨s,hs⟩:=d.step _ t
    exact Ex_open.mpr ⟨-s.1,by rw [map_neg]; exact hs.1⟩
lemma Flow.unique (h: Flow f e z p x y) (k: Flow f e z p x' y)
    (d: ConeExact O A f e z): x = x':=
  sub_eq_zero.mp (Flow.unique0 (p:=p) (by
    simpa only [sub_eq_add_neg,add_neg_cancel] using h.add k.neg) d)
lemma Flow.sur (d: ConeExact O A f e z) (hy: pureH (p+1) y):
    ∃ x: H O,Flow f e z p x y:=by
  obtain ⟨c,hc,rfl⟩:=hy
  obtain ⟨⟨b,a,w⟩,ht⟩:=d.step (p:=p) (0,0,c) ⟨by simp [d3],by simp [d3],
    by simpa [d3] using hc⟩
  refine ⟨_,b,a,by simpa [d3] using ht.1,by
    have k: 0 - (δ a + cu (p+2) e b) ∈ V O:=ht.2.1
    rwa [zero_sub,neg_mem_iff] at k,rfl,?_⟩
  symm
  apply cls_eq
  apply Ex_open.mpr
  exact ⟨-w,by rw [map_neg,sub_sub]; exact ht.2.2⟩
lemma Flow.mul (h: Flow f e z p x y) (d: Dta O A f e z)
    (hu: pureH q x') (hr: r = p+q):
    Flow f e z r (x*x') (y*act d.arr x'):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  obtain ⟨u,hu,rfl⟩:=hu
  refine ⟨cu r b u,cu (r+1) a u,cu_cy hr hb hu,?_,(cls_mul hr hb hu).symm,?_⟩
  · have l:=V_cul (n:=r+2) ha u
    rw [map_add,LinearMap.add_apply,cu_assoc e b u (by omega) hr (by omega)] at l
    rw [δ_cu (by omega),add_right_comm (cu (r+2) (δ a) u)]
    exact add_mem l (Submodule.smul_mem _ _ (V_cur _ hu))
  rw [act_cls _ hu,cls_mul (r:=r+1) (by omega) (d.closed hb ha) (d.arr.cyc hu)]
  rw [pull_cu,pull_cu,map_add (cu (r+1)),LinearMap.add_apply,
    cu_assoc z (pull f b) (pull f u) (by omega) hr (by omega)]
variable {S T: Type} [TopologicalSpace S] [TopologicalSpace T] {U: Set S} {B: Set T}
variable {l: S → X} {j: T → Y} {g: T → S}
lemma Flow.nat (h: Flow f e z p x y) (d: Dta O A f e z)
    (hl: Arrow U O l) (hj: Arrow B A j) (hg: l ∘ g = f ∘ j):
    Flow g (pull l e) (pull j z) p (act hl x) (act hj y):=by
  obtain ⟨b,a,hb,ha,rfl,rfl⟩:=h
  refine ⟨pull l b,pull l a,hl.cyc hb,?_,(act_cls hl hb).symm,?_⟩
  · rw [δ_pull,← pull_cu,← map_add]
    exact hl.van ha
  rw [act_cls hj (d.closed hb ha),map_add (pull j),pull_cu]
  have hh {n} (u: Cochain X n): pull g (pull l u) = pull j (pull f u):=
    congrArg (fun k: T → X ↦ pull k u) hg
  rw [hh,hh]
lemma Dta.act_zero (d: Dta O A f e z): act d.arr (cls O e) = 0:=by
  rw [act_cls _ d.cy]
  exact cls_zero (Ex_open.mpr ⟨z,by simpa using neg_mem d.prim⟩)
variable {N: Set S} {π: X → S} {u: H A}
structure ProjD (r: ℕ) (hπ: Arrow O N π) (d: ConeExact O A f e z)
    (u: H A): Prop where
  top: Flow f e z (2*r) (cls O e ^ r) u
  pair: PairH (2*r+1) (hπ.comp d.arr) u
namespace ProjD
variable {hπ: Arrow O N π} {d: ConeExact O A f e z}
variable (D: ProjD r hπ d u)
include D
lemma trace_val (h: Flow f e z p x y):
    ∃ v,Grade (2*r) p v ∧ cls O e ^ r * act hπ v = x:=by
  obtain ⟨w,v,hw,hv,g⟩:=D.pair.span (h.pure d.toDta).2
  rw [← g] at h
  refine ⟨v,?_,?_⟩
  · rcases hv with ⟨q,eq,hq⟩|hv
    · exact .inl ⟨q,by omega,hq⟩
    exact .inr hv
  have h₁:=Flow.base d.toDta (hw.act hπ)
  rw [act_comp] at h₁
  rcases hv with ⟨q,eq,hq⟩|rfl
  · have h₂:=D.top.mul d.toDta (hq.act hπ) (r:=p) (by omega)
    rw [act_comp] at h₂
    have hh:=h₁.add h₂
    rw [zero_add] at hh
    exact hh.unique h d
  rw [map_zero,mul_zero,add_zero] at h
  rw [map_zero,mul_zero]
  exact h₁.unique h d
lemma kill_top (hx: pureH p x) (he: cls O e * x = 0):
    ∃ v,Grade (2*r) p v ∧ cls O e ^ r * act hπ v = x:=by
  obtain ⟨y,hy⟩:=Flow.exists_of_zero d.toDta hx he
  exact D.trace_val hy
lemma van_pow {i: ℕ} (hi: i ≤ r) (hx: pureH p x) (he: cls O e ^ i * x = 0):
    act d.arr x = 0:=by
  induction i generalizing x with
  | zero => simp at he; rw [he,map_zero]
  | succ i ih =>
    have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
    rw [pow_succ',mul_assoc] at he
    obtain ⟨v,hv,g⟩:=D.kill_top ((hc.pow i).mul hx rfl) he
    have ht: pureH p (cls O e ^ (r-i) * act hπ v):=by
      rcases hv with ⟨q,eq,hq⟩|rfl
      · exact (hc.pow _).mul (hq.act hπ) (by omega)
      rw [map_zero,mul_zero]
      exact pure_zero _ _
    have h:=ih (by omega) (hx.sub ht) (by
      rw [mul_sub,← mul_assoc,← pow_add,show i+(r-i)=r by omega,g,sub_self])
    rwa [map_sub,map_mul,map_pow,d.act_zero,zero_pow (by omega: r-i ≠ 0),
      zero_mul,sub_zero] at h
lemma ind_top {v: H N} (hv: pureH p v) (he: cls O e ^ r * act hπ v = 0): v = 0:=
  D.pair.inj hv (by rw [← act_comp hπ d.arr]; exact D.van_pow le_rfl (hv.act hπ) he)
end ProjD
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y S: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {O: Set X} {A: Set Y} {N: Set S} {p q r: ℕ}
variable {e: Cochain X 2} {z: Cochain Y 1} {f: Y → X}
variable {π: X → S} {u: H A} {x: H O}
def pwt (r: ℕ): Fin (r+1) → ℕ:=fun i ↦ 2*i.val
def PB (d r: ℕ) (hπ: Arrow O N π) (a: H O):=
  HB d (pwt r) hπ (fun i ↦ a^i.val)
lemma ConeExact.ker0 (h: ConeExact O A f e z) (hx: pureH 0 x)
    (he: act h.arr x = 0): x = 0:=by
  obtain ⟨a,ha,rfl⟩:=hx
  rw [act_cls _ ha,cls_zero_iff (h.arr.cyc ha)] at he
  exact cls_zero (h.init a ⟨by simp [d0],ha,he⟩)
namespace ProjD
variable {hπ: Arrow O N π} {d: ConeExact O A f e z}
variable (D: ProjD r hπ d u)
include D
lemma reduce (hx: pureH p x): ∃ v,pureH p v ∧ act d.arr (x - act hπ v) = 0:=by
  obtain ⟨v,b,hv,hb,g⟩:=D.pair.span (hx.act d.arr)
  refine ⟨v,hv,?_⟩
  rw [map_sub,act_comp,← g,add_sub_cancel_left]
  suffices b = 0 by rw [this,map_zero,mul_zero]
  rcases hb with ⟨q,eq,hq⟩|h
  · subst p
    have h₁:=Flow.base d.toDta (hv.act hπ)
    rw [act_comp] at h₁
    have h₂:=D.top.mul d.toDta (hq.act hπ) (r:=q+2*r) (by omega)
    rw [act_comp] at h₂
    have ht:=h₁.add h₂
    rw [zero_add,g] at ht
    exact D.ind_top hq (ht.unique (Flow.base d.toDta hx) d)
  exact h
lemma last_zero: cls O e ^ (r+1) = 0:=by
  rw [pow_succ']
  exact D.top.zero d.toDta
lemma base_span {v: H N} (hv: pureH p v):
    ∃ a: Fin (r+1) → H N,(∀ i,Grade (pwt r i) p (a i)) ∧
      exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = act hπ v:=by
  refine ⟨fun i ↦ if i = 0 then v else 0,fun i ↦ ?_,?_⟩
  · dsimp only
    split
    · subst i
      exact .inl ⟨p,by simp [pwt],hv⟩
    exact .inr rfl
  simp [exH,Fin.sum_univ_succ]
lemma shift {v: H N} (hv: pureH (p+2) v) {a: Fin (r+1) → H N}
    (ha: ∀ i,Grade (pwt r i) p (a i)):
    ∃ b: Fin (r+1) → H N,(∀ i,Grade (pwt r i) (p+2) (b i)) ∧
      exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) b = act hπ v +
        exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a * cls O e:=by
  let b: Fin (r+1) → H N:=Fin.cons v fun i ↦ a i.castSucc
  refine ⟨b,fun i ↦ ?_,?_⟩
  · induction i using Fin.cases with
    | zero => exact .inl ⟨p+2,rfl,hv⟩
    | succ i =>
      simp only [b,Fin.cons_succ]
      rcases ha i.castSucc with ⟨q,h,hq⟩|h
      · refine .inl ⟨q,?_,hq⟩
        simp only [pwt,Fin.val_castSucc,Fin.val_succ] at *
        omega
      exact .inr h
  unfold exH
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (n:=r),add_mul,Finset.sum_mul]
  simp only [b,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,
    Fin.val_castSucc,Fin.val_last,mul_assoc,← pow_succ,D.last_zero,mul_zero,add_zero]
variable [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
lemma span (hx: pureH p x): ∃ a: Fin (r+1) → H N,
    (∀ i,Grade (pwt r i) p (a i)) ∧
    exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = x:=by
  induction p using Nat.twoStepInduction generalizing x with
  | zero =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    rw [sub_eq_zero.mp (d.ker0 (hx.sub (hv.act hπ)) g)]
    exact D.base_span hv
  | one =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    rw [sub_eq_zero.mp (d.ker1 (hx.sub (hv.act hπ)) g)]
    exact D.base_span hv
  | more p ih _ =>
    obtain ⟨v,hv,g⟩:=D.reduce hx
    obtain ⟨y,hy,k⟩:=d.ker (hx.sub (hv.act hπ)) g
    obtain ⟨a,ha,rfl⟩:=ih hy
    have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
    rw [(positive_comm hc even_two (by decide) _).eq] at k
    rw [(sub_eq_iff_eq_add'.mp k)]
    exact D.shift hv ha
lemma independent {a: Fin (r+1) → H N} (ha: ∀ i,Grade (pwt r i) p (a i))
    (he: exH hπ (fun i: Fin (r+1) ↦ cls O e ^ i.val) a = 0) (i: Fin (r+1)):
    a i = 0:=by
  have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h:=congrArg (fun y ↦ y * cls O e ^ (r-i.val)) he
    simp only [exH,Finset.sum_mul,zero_mul,mul_assoc,← pow_add] at h
    rw [Finset.sum_eq_single i] at h
    · rw [show i.val + (r-i.val) = r by omega,
        ← ((positive_comm hc even_two (by decide) _).pow_left _).eq] at h
      rcases ha i with ⟨q,_,hq⟩|h0
      · exact D.ind_top hq h
      exact h0
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt|hgt
      · rw [ih j hlt,map_zero,zero_mul]
      rw [show j.val + (r-i.val) = r+1+(j.val-i.val-1) by omega,
        pow_add,D.last_zero,zero_mul,mul_zero]
    · simp
lemma basis (n: ℕ): PB n r hπ (cls O e):=by
  intro p _ x hx
  obtain ⟨a,ha,g⟩:=D.span hx
  refine ⟨a,⟨ha,g⟩,?_⟩
  rintro b ⟨hb,k⟩
  funext i
  exact sub_eq_zero.mp (D.independent (fun j ↦ (hb j).sub (ha j))
    (by rw [exH_sub,k,g,sub_self]) i)
end ProjD
lemma ConeExact.top_flow [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
    (d: ConeExact O A f e z) (hn: O.Nonempty)
    (hu: SphereH (2*r+1) d.arr.src u) (he: cls O e ^ (r+1) = 0):
    ∃ v,Flow f e z (2*r) (cls O e ^ r) v ∧ SphereH (2*r+1) d.arr.src v:=by
  have hc: pureH 2 (cls O e):=⟨e,d.cy,rfl⟩
  have h: ∀ i ≤ r,cls O e ^ i ≠ 0:=by
    intro i hi
    induction i with
    | zero => rw [pow_zero]; exact H_ne hn.choose_spec
    | succ i ih =>
      rw [pow_succ']
      intro hz
      apply ih (by omega)
      apply d.inj_mul _ (hc.pow i) hz
      intro y hy
      exact ⟨0,pure_zero _ _,by rw [(hu.span hy).1 (by omega),map_zero]⟩
  rw [pow_succ'] at he
  obtain ⟨v,hv⟩:=Flow.exists_of_zero d.toDta (hc.pow r) he
  refine ⟨v,hv,hu.other (hv.pure d.toDta).2 ?_⟩
  rintro rfl
  exact h r le_rfl (hv.unique0 d)
lemma HB.change {ι: Type} [Fintype ι] {w: ι → ℕ} {b: ι → H O}
    {π': Y → S} (hπ: Arrow O N π) (hπ': Arrow A N π')
    (hf: Arrow A O f) (hb: Bijective (act hf)) (hc: EqOn (π ∘ f) π' A)
    (h: HB p w hπ b): HB p w hπ' (fun i ↦ act hf (b i)):=by
  have g (a: ι → H N): exH hπ' (fun i ↦ act hf (b i)) a = act hf (exH hπ b a):=by
    simp only [exH,map_sum,map_mul,act_comp,act_congr (hπ.comp hf) hπ' hc]
  intro q hq y hy
  obtain ⟨x,hx,rfl⟩:=hy.pre hf hb.2
  obtain ⟨a,⟨ha,k⟩,uniq⟩:=h hq hx
  refine ⟨a,⟨ha,by rw [g,k]⟩,?_⟩
  rintro b ⟨h₁,h₂⟩
  rw [g] at h₂
  exact uniq b ⟨h₁,hb.1 h₂⟩
lemma PB.change {π': Y → S} (hπ: Arrow O N π) (hπ': Arrow A N π')
    (hf: Arrow A O f) (hb: Bijective (act hf)) (hc: EqOn (π ∘ f) π' A)
    (h: PB p r hπ x): PB p r hπ' (act hf x):=by
  simpa only [PB,map_pow] using HB.change hπ hπ' hf hb hc h
lemma PB.inject {hπ: Arrow O N π} (h: PB p r hπ x) {i: ℕ} (hi: i ≤ r)
    {a: H N} (ha: pureH q a) (hp: q+2*i ≤ p) (he: act hπ a * x ^ i = 0):
    a = 0:=by
  let j: Fin (r+1):=⟨i,by omega⟩
  let b: Fin (r+1) → H N:=fun k ↦ if k = j then a else 0
  have hb (k: Fin (r+1)): Grade (pwt r k) (q+2*i) (b k):=by
    unfold b
    split
    · subst k; exact .inl ⟨q,rfl,ha⟩
    exact .inr rfl
  have hz:=HB.zero h hp hb (by simp [exH,b,apply_ite (act hπ),ite_mul,j,he]) j
  simpa [b] using hz
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open InnerProductSpace Module
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {X: Type} [TopologicalSpace X] {x: X}
def rat (v w: V):=inner ℂ v w / inner ℂ v v
lemma rat_self {v: V} (h: v ≠ 0): rat v v = 1:=div_self (inner_self_ne_zero.mpr h)
lemma rat_smul {a b: ℂ} (ha: a ≠ 0) (v w: V):
    rat (a • v) (b • w) = rat v w * b / a:=by
  simp only [rat,inner_smul_left,inner_smul_right]
  have hn:=(map_ne_zero (starRingEnd ℂ)).mpr ha
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
lemma rat_cont {v w: X → V} (hv: ContinuousAt v x) (hw: ContinuousAt w x)
    (hn: v x ≠ 0): ContinuousAt (fun x ↦ rat (v x) (w x)) x:=
  (hv.inner hw).div (hv.inner hv) (inner_self_ne_zero.mpr hn)
lemma gauge_frame {v w: X → V} {a: X → ℂ} (hn: v x ≠ 0) (hc: ContinuousAt w x)
    (he: ∀ᶠ y in 𝓝 x,v y = a y • w y ∧ a y ≠ 0):
    Gauge x (fun z ↦ rat (v z.1) (v z.2)) a:=by
  have hw: w x ≠ 0:=fun h ↦ hn (by rw [he.self_of_nhds.1,h,smul_zero])
  refine ⟨he.mono fun _ h ↦ h.2,?_⟩
  have k:=rat_cont (hc.comp (continuous_fst.continuousAt (x:=(x,x))))
    (hc.comp continuous_snd.continuousAt) hw
  have h:=k.tendsto
  simp only [comp_apply,rat_self hw] at h
  apply h.congr'
  filter_upwards [continuous_fst.continuousAt.eventually he,
    continuous_snd.continuousAt.eventually he] with y h1 h2
  simp only [h1.1,h2.1,rat_smul h1.2]
  field_simp [h1.2,h2.2]
def rproj (v: V): V →L[ℂ] V:=
  (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v
lemma rproj_apply (v w: V): rproj v w = rat v w • v:=by
  simp [rproj,rat,smul_smul,div_eq_mul_inv,mul_comm]
lemma rproj_cont {v: V} (hv: v ≠ 0): ContinuousAt rproj v:=
  ((continuousAt_id.inner (𝕜:=ℂ) continuousAt_id).inv₀ (inner_self_ne_zero.mpr hv)).smul
    ((((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
      (innerSL ℂ (E:=V)).continuous).continuousAt).clm_apply continuousAt_id)
lemma rproj_smul {a: ℂ} (ha: a ≠ 0) (v: V): rproj (a • v) = rproj v:=by
  ext w
  rw [rproj_apply,rproj_apply,show rat (a • v) w = rat v w * 1 / a by
    simpa using rat_smul (b:=1) ha v w,smul_smul,div_mul_cancel₀ _ ha,mul_one]
def CPt (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]:=
  {p: V →L[ℂ] V // ∃ v,v ≠ 0 ∧ rproj v = p}
  deriving TopologicalSpace
instance: MetricSpace (CPt V):=inferInstanceAs (MetricSpace {p: V →L[ℂ] V // ∃ v,v ≠ 0 ∧ rproj v = p})
def rep (p: CPt V):=p.property.choose
lemma rep_ne (p: CPt V): rep p ≠ 0:=p.property.choose_spec.1
lemma rep_eq (p: CPt V): rproj (rep p) = p.val:=p.property.choose_spec.2
lemma rep_apply (p: CPt V) (v: V): p.val v = rat (rep p) v • rep p:=by
  rw [← rep_eq p,rproj_apply]
lemma rep_fix (p: CPt V): p.val (rep p) = rep p:=by
  rw [rep_apply,rat_self (rep_ne _),one_smul]
def angleR (p: CPt V × CPt V):=rat (rep p.1) (rep p.2)
def region (f: V →L[ℂ] ℂ):={p: CPt V | f (rep p) ≠ 0}
def unitR (f: V →L[ℂ] ℂ) (p: CPt V):=(f (rep p))⁻¹ • rep p
lemma unitR_cont {f: V →L[ℂ] ℂ} {p: CPt V} (hp: p ∈ region f):
    ContinuousAt (unitR f) p ∧ region f ∈ 𝓝 p:=by
  let u:=fun q: CPt V ↦ q.val (rep p)
  have h: Continuous u:=continuous_subtype_val.clm_apply continuous_const
  have e: f (u p) ≠ 0:=by unfold u; rw [rep_fix]; exact hp
  have hf:=f.continuous.comp h
  have he:=hf.continuousAt.eventually_ne e
  have hn: ∀ᶠ q in 𝓝 p,rat (rep q) (rep p) ≠ 0 ∧ f (rep q) ≠ 0:=by
    filter_upwards [he] with q hq
    simp only [comp_apply,u,rep_apply,map_smul,smul_eq_mul,mul_ne_zero_iff] at hq
    exact hq
  refine ⟨((hf.continuousAt.inv₀ e).smul h.continuousAt).congr ?_,hn.mono fun _ h ↦ h.2⟩
  filter_upwards [hn] with q hq
  simp [u,unitR,rep_apply,smul_smul,mul_assoc,hq.1]
lemma region_open (f: V →L[ℂ] ℂ): IsOpen (region f):=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ (unitR_cont h).2
lemma unitR_gauge {f: V →L[ℂ] ℂ} {p: CPt V} (hp: p ∈ region f):
    Gauge p angleR (f ∘ rep):=by
  refine gauge_frame (rep_ne _) (unitR_cont hp).1 ?_
  filter_upwards [(region_open f).eventually_mem hp] with q hq
  exact ⟨(smul_inv_smul₀ (show f (rep q) ≠ 0 from hq) _).symm,hq⟩
lemma angleR_flat: Flat univ (angleR (V:=V)):=
  fun p _ ↦ (unitR_gauge (p:=p) (f:=innerSL ℂ (rep p))
    (inner_self_ne_zero.mpr (rep_ne _))).twist
variable [Nontrivial V]
def ray (v: V): CPt V:=by
  classical
  exact if h: v ≠ 0 then ⟨rproj v,v,h,rfl⟩ else
    ⟨rproj (exists_ne (0: V)).choose,_,(exists_ne (0: V)).choose_spec,rfl⟩
lemma ray_val {v: V} (hv: v ≠ 0): (ray v).val = rproj v:=by simp [ray,hv]
lemma ray_cont {v: V} (hv: v ≠ 0): ContinuousAt ray v:=by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (rproj_cont hv).congr
  filter_upwards [continuousAt_id.eventually_ne hv] with w hw using (ray_val hw).symm
lemma ray_rep (p: CPt V): ray (rep p) = p:=
  Subtype.ext ((ray_val (rep_ne _)).trans (rep_eq _))
lemma ray_smul {a: ℂ} (ha: a ≠ 0) {v: V} (hv: v ≠ 0): ray (a • v) = ray v:=by
  apply Subtype.ext
  rw [ray_val (smul_ne_zero ha hv),ray_val hv,rproj_smul ha]
def scalarR (v: V):=rat (rep (ray v)) v
lemma scalarR_eq {v: V} (hv: v ≠ 0): scalarR v • rep (ray v) = v:=by
  rw [scalarR,← rep_apply,ray_val hv,rproj_apply,rat_self hv,one_smul]
lemma scalarR_ne {v: V} (hv: v ≠ 0): scalarR v ≠ 0:=by
  intro h
  have e:=scalarR_eq hv
  rw [h,zero_smul] at e
  exact hv e.symm
lemma scalarR_gauge {v: V} (hv: v ≠ 0):
    Gauge v (angleR ∘ Prod.map ray ray) (fun w ↦ (scalarR w)⁻¹):=by
  refine gauge_frame (v:=rep ∘ ray) (rep_ne _) continuousAt_id ?_
  filter_upwards [continuousAt_id.eventually_ne hv] with w hw
  exact ⟨((inv_smul_eq_iff₀ (scalarR_ne hw)).mpr (scalarR_eq hw).symm).symm,inv_ne_zero (scalarR_ne hw)⟩
instance [FiniteDimensional ℂ V]: CompactSpace (CPt V):=by
  have: FiniteDimensional ℝ V:=FiniteDimensional.trans ℝ ℂ V
  have h: ContinuousOn ray (Metric.sphere (0: V) 1):=by
    intro v hv
    exact (ray_cont (norm_ne_zero_iff.mp (by simpa [Metric.mem_sphere] using
      (show dist v 0 ≠ 0 from (Metric.mem_sphere.mp hv) ▸ one_ne_zero)))).continuousWithinAt
  constructor
  convert (isCompact_sphere (0: V) 1).image_of_continuousOn h
  symm
  apply eq_univ_of_forall
  intro p
  have hn:=(rep_ne p)
  refine ⟨(‖rep p‖: ℂ)⁻¹ • rep p,?_,?_⟩
  · simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℂ) hn
  · rw [ray_smul (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hn)) hn,ray_rep]
lemma ray_arrow: Arrow (punct V) univ ray:=
  ⟨punct_open _,fun _ h ↦ (ray_cont h).continuousWithinAt,fun _ _ ↦ trivial⟩
lemma region_ray (f: V →L[ℂ] ℂ) {v: V} (hv: v ≠ 0):
    ray v ∈ region f ↔ f v ≠ 0:=by
  have e: scalarR v * f (rep (ray v)) = f v:=by
    rw [← smul_eq_mul,← map_smul,scalarR_eq hv]
  rw [← e,mul_ne_zero_iff,and_iff_right (scalarR_ne hv)]
  rfl
lemma unitR_ray {f: V →L[ℂ] ℂ} {v: V} (hv: v ≠ 0) (hf: f v ≠ 0):
    f v • unitR f (ray v) = v:=by
  have he: f (rep (ray v)) ≠ 0:=(region_ray _ hv).mpr hf
  have e: scalarR v * f (rep (ray v)) = f v:=by
    rw [← smul_eq_mul,← map_smul,scalarR_eq hv]
  rw [unitR,smul_smul,← e,mul_inv_cancel_right₀ he,scalarR_eq hv]
lemma unitR_id {f: V →L[ℂ] ℂ} {p: CPt V} (h: p ∈ region f):
    f (unitR f p) = 1 ∧ ray (unitR f p) = p:=by
  change f (rep p) ≠ 0 at h
  rw [unitR,ray_smul (inv_ne_zero h) (rep_ne _),ray_rep,map_smul,smul_eq_mul,inv_mul_cancel₀ h]
  exact ⟨rfl,rfl⟩
lemma unitR_ne {f: V →L[ℂ] ℂ} {p: CPt V} (h: p ∈ region f): unitR f p ≠ 0:=
  smul_ne_zero (inv_ne_zero (show f (rep p) ≠ 0 from h)) (rep_ne _)
lemma gauge_pull {a: X × X → ℂ} {v: X → ℂ} {Y: Type} [TopologicalSpace Y]
    {y: Y} {f: Y → X} (h: Gauge (f y) a v) (hf: ContinuousAt f y):
    Gauge y (a ∘ Prod.map f f) (v ∘ f):=
  ⟨hf.eventually h.1,h.2.comp ((hf.comp continuous_fst.continuousAt).prodMk_nhds
    (hf.comp continuous_snd.continuousAt))⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {O: Set X} {p r: ℕ}
lemma cover_prod [CompletelyNormalSpace X] {ι: Type} (s: List ι) (F: ι → Set X)
    (op: ∀ i,IsOpen (F i)) (x: ι → H O) (hx: ∀ i,pureH p (x i))
    (ho: IsOpen O) (hc: O ⊆ ⋃ i ∈ s,F i)
    (hz: ∀ i ∈ s,∀ U,∀ hu: IsOpen U,∀ h: U ⊆ O,U ⊆ F i → res hu h (x i) = 0):
    (s.map x).prod = 0:=by
  have hu: ∀ t: List ι,pureH (p*t.length) (t.map x).prod:=by
    intro t
    induction t with
    | nil => simpa using pure_one O
    | cons i t ih =>
      rw [List.map_cons,List.prod_cons]
      exact (hx i).mul ih (by simp [Nat.mul_succ,Nat.add_comm])
  induction s generalizing O with
  | nil =>
    obtain ⟨b,hb,e⟩:=hu []
    rw [← e]
    exact cls_zero (V_le_Ex _ _ _ fun z h ↦ by simpa using hc h)
  | cons i s ih =>
    let W:=O ∩ ⋃ j ∈ s,F j
    have hw: IsOpen W:=ho.inter (isOpen_biUnion fun j _ ↦ op j)
    have hn: W ⊆ O:=inter_subset_left
    rw [List.map_cons,List.prod_cons]
    apply cover_mul (hx i) (hu s) (ho.inter (op i)) hw inter_subset_left hn
    · intro z h
      obtain ⟨j,hj,hzz⟩:=mem_iUnion₂.mp (hc h)
      rcases List.mem_cons.mp hj with rfl|hj
      · exact .inl ⟨h,hzz⟩
      exact .inr ⟨h,mem_iUnion₂.mpr ⟨j,hj,hzz⟩⟩
    · exact hz i List.mem_cons_self _ _ _ inter_subset_right
    rw [map_list_prod,List.map_map]
    apply ih (res hw hn ∘ x) (fun j ↦ (hx j).act (incH hw hn)) hw inter_subset_right
    · intro j hj U hU hUO hUj
      rw [comp_apply,res_comp]
      exact hz j (List.mem_cons_of_mem i hj) U hU _ hUj
    intro t
    simpa only [map_list_prod,List.map_map] using! (hu t).act (incH hw hn)
lemma cover_pow [CompletelyNormalSpace X] (F: Fin r → Set X)
    (op: ∀ i,IsOpen (F i)) {x: H O} (hx: pureH p x)
    (ho: IsOpen O) (hc: O ⊆ ⋃ i,F i)
    (hz: ∀ i,∀ U,∀ hu: IsOpen U,∀ h: U ⊆ O,U ⊆ F i → res hu h x = 0):
    x^r = 0:=by
  have h:=cover_prod (List.finRange r) F op (fun _ ↦ x) (fun _ ↦ hx) ho
    (by simpa using hc) (fun i _ ↦ hz i)
  simpa [List.map_const'] using h
variable {B: Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [Nontrivial B]
def hopfR (x: X × B):=(x.1,ray x.2)
abbrev kernelR: (X × CPt B) × (X × CPt B) → ℂ:=angleR ∘ Prod.map Prod.snd Prod.snd
def betaR: Cochain (X × B) 1:=
  arcC (adjust (kernelR ∘ Prod.map hopfR hopfR) (fun y ↦ (scalarR y.2)⁻¹))
lemma hopfData (ho: IsOpen O): Dta (O ×ˢ univ) (O ×ˢ punct B) hopfR (curlC kernelR) betaR:=by
  refine ⟨ray_arrow.prod ho,(angleR_flat.act (secondH ho isOpen_univ)).cyc,?_⟩
  rw [← neg_sub]
  apply neg_mem
  intro x hx
  exact (gauge_pull (f:=Prod.snd) (y:=x) (scalarR_gauge hx.2) continuous_snd.continuousAt).van
variable {U: Set (X × CPt B)} {L: B →L[ℂ] ℂ}
def horizR (x: X × B):=(hopfR x,L x.2)
lemma ker_gauge {x: X × CPt B} (h: x.2 ∈ region L):
    Gauge x kernelR ((L ∘ rep) ∘ Prod.snd):=by
  unfold kernelR
  exact gauge_pull (f:=Prod.snd) (y:=x) (unitR_gauge h) continuous_snd.continuousAt
variable [TopologicalSpace.MetrizableSpace X]
lemma horizR_iso (ho: IsOpen O) (hu: IsOpen U) (h: U ⊆ O ×ˢ univ) (hl: U ⊆ O ×ˢ region L):
    ∃ hg: Arrow ((O ×ˢ punct B) ∩ hopfR ⁻¹' U) (U ×ˢ punct ℂ) (horizR (L:=L)),
      Bijective (act hg):=by
  let A:=(O ×ˢ punct B) ∩ hopfR ⁻¹' U
  have k:=(hopfData (B:=B) ho).arr.part hu
  have ne (x: X × B) (hx: x ∈ A): L x.2 ≠ 0:=(region_ray _ hx.1.2).mp (hl hx.2).2
  have hg: Arrow A (U ×ˢ punct ℂ) (horizR (L:=L)):=
    ⟨k.src,k.cont.prodMk (L.continuous.comp continuous_snd).continuousOn,
      fun x hx ↦ ⟨hx.2,ne x hx⟩⟩
  let g:=fun x: (X × CPt B) × ℂ ↦ (x.1.1,x.2 • unitR L x.1.2)
  have hi: ∀ x ∈ U ×ˢ punct ℂ,horizR (L:=L) (g x) = x:=by
    intro x hx
    have e:=(hl hx.1).2
    simp only [horizR,g,hopfR,ray_smul (show x.2 ≠ 0 from hx.2) (unitR_ne e),map_smul,
      (unitR_id e).1,(unitR_id e).2,smul_eq_mul,mul_one]
  refine ⟨hg,act_equiv hg (r:=g) ⟨hu.prod (punct_open _),?_,?_⟩ ?_ hi⟩
  · intro x hx
    have hc: ContinuousAt (fun y: (X × CPt B) × ℂ ↦ unitR L y.1.2) x:=
      (unitR_cont (hl hx.1).2).1.comp (f:=fun y: (X × CPt B) × ℂ ↦ y.1.2)
        continuous_fst.snd.continuousAt
    exact continuous_fst.fst.continuousWithinAt.prodMk
      (continuous_snd.continuousWithinAt.smul hc.continuousWithinAt)
  · intro x hx
    exact ⟨⟨(h hx.1).1,smul_ne_zero (show x.2 ≠ 0 from hx.2) (unitR_ne (hl hx.1).2)⟩,
      show hopfR (g x) ∈ U by rw [show hopfR (g x) = x.1 from congrArg Prod.fst (hi x hx)]; exact hx.1⟩
  · intro x hx
    exact Prod.ext rfl (unitR_ray hx.1.2 (ne x hx))
set_option maxHeartbeats 230000 in
lemma hopfLocal (ho: IsOpen O) (hu: IsOpen U)
    (h: U ⊆ O ×ˢ univ) (hl: U ⊆ O ×ˢ region L):
    ConeExact U ((O ×ˢ punct B) ∩ hopfR ⁻¹' U) hopfR (curlC kernelR) betaR:=by
  let A:=(O ×ˢ punct B) ∩ hopfR ⁻¹' U
  let v: X × B → ℂ:=fun x ↦ (scalarR x.2)⁻¹
  let w: X × CPt B → ℂ:=(L ∘ rep) ∘ Prod.snd
  let a: (X × B) × (X × B) → ℂ:=kernelR ∘ Prod.map hopfR hopfR
  have d:=(hopfData ho).part hu h
  have hw (x) (hx: x ∈ U): Gauge x kernelR w:=
    ker_gauge (hl hx).2
  refine TrivDta.exact (v:=arcC (adjust kernelR w)) ⟨d,?_,?_⟩
  · rw [← neg_sub]
    exact neg_mem (show curlC kernelR - δ (arcC (adjust kernelR w)) ∈ V U from
      fun x hx ↦ (hw x hx).van)
  have hv (x) (hx: x ∈ A): Gauge x a v:=
    gauge_pull (f:=Prod.snd) (y:=x) (scalarR_gauge hx.1.2) continuous_snd.continuousAt
  have hk (x) (hx: x ∈ A): Gauge x a (w ∘ hopfR):=
    gauge_pull (f:=hopfR) (y:=x) (hw _ hx.2) (d.arr.cont.continuousAt (d.arr.src.mem_nhds hx))
  obtain ⟨hg,hb⟩:=horizR_iso ho hu h hl
  have hh:=(secondH hu (punct_open ℂ)).comp hg
  have he: EqOn ((w ∘ hopfR) / v) (Prod.snd ∘ horizR (L:=L)) A:=by
    intro x hx
    change L (rep (ray x.2)) / (scalarR x.2)⁻¹ = L x.2
    rw [div_inv_eq_mul,mul_comm,← smul_eq_mul,← map_smul,scalarR_eq hx.1.2]
  have hn: Arrow A (punct ℂ) ((w ∘ hopfR) / v):=
    ⟨d.arr.src,hh.cont.congr he,fun x hx ↦ (he hx).symm ▸ hh.maps hx⟩
  change PairH 1 d.arr (cls A (arcC (adjust a v) - arcC (adjust a (w ∘ hopfR))))
  rw [gauge_sub hv hk hn,act_congr hn hh he,← act_comp]
  exact PairH.lift hg hb (winding_sphere.2 hu)
variable [FiniteDimensional ℂ B]
lemma coord_cover (hd: Module.finrank ℂ B = r):
    ∃ L: Fin r → B →L[ℂ] ℂ,∀ p: CPt B,∃ i,p ∈ region (L i):=by
  let b:=Module.finBasisOfFinrankEq ℂ B hd
  refine ⟨fun i ↦ (b.coord i).toContinuousLinearMap,?_⟩
  intro p
  by_contra! h
  apply rep_ne p
  apply b.ext_elem
  intro i
  rw [map_zero,Finsupp.zero_apply]
  exact not_ne_iff.mp (h i)
lemma hopf_exact (ho: IsOpen O):
    ConeExact (O ×ˢ univ) (O ×ˢ punct B) hopfR (curlC kernelR) betaR:=by
  obtain ⟨L,hL⟩:=coord_cover (B:=B) rfl
  apply ConeExact.cover (hopfData ho) (ho.prod isOpen_univ) Finset.univ
    (fun i ↦ O ×ˢ region (L i)) (fun i ↦ ho.prod (region_open _))
  · intro x hx
    obtain ⟨i,hi⟩:=hL x.2
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx.1,hi⟩
  exact fun _ _ _ hu h hl ↦ hopfLocal ho hu h hl
set_option maxHeartbeats 230000 in
lemma hopf_power (ho: IsOpen O) (hd: Module.finrank ℂ B = r):
    curl (O ×ˢ (univ: Set (CPt B))) kernelR ^ r = 0:=by
  obtain ⟨L,hL⟩:=coord_cover hd
  have hk: Flat (O ×ˢ univ) (kernelR (X:=X) (B:=B)):=
    angleR_flat.act (secondH ho isOpen_univ)
  apply cover_pow (fun i ↦ O ×ˢ region (L i)) (fun i ↦ ho.prod (region_open _))
    hk.pure (ho.prod isOpen_univ)
  · intro x hx
    obtain ⟨i,hi⟩:=hL x.2
    exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
  intro i U hu h hl
  rw [curl,res_cls hu h hk.cyc]
  exact curl_zero (a:=kernelR) (v:=(L i ∘ rep) ∘ Prod.snd) (fun _ hx ↦
    ker_gauge (hl hx).2)
lemma insert_unit {Z: Type} [TopologicalSpace Z] {W: Set Z} (hw: IsOpen W):
    Arrow W ((univ: Set Unit) ×ˢ W) (fun z ↦ ((),z)):=
  ⟨hw,continuousOn_const.prodMk continuousOn_id,fun _ h ↦ ⟨trivial,h⟩⟩
lemma ray_basis (ho: IsOpen O) (hd: Module.finrank ℂ B = r+1) (n: ℕ):
    PB n r (firstH ho isOpen_univ) (curl (O ×ˢ (univ: Set (CPt B))) kernelR):=by
  have: FiniteDimensional ℝ B:=FiniteDimensional.trans ℝ ℂ B
  obtain ⟨u,hu⟩:=sphere_dim (V:=B) (r:=2*r+1) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ B,Complex.finrank_real_complex,hd]; omega)
  have d:=hopf_exact (B:=B) (isOpen_univ (X:=Unit))
  have h:=hu.equiv (ha:=d.arr.src) (secondH (isOpen_univ (X:=Unit)) (punct_open B))
    (insert_unit (punct_open B)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨z,hz,hs⟩:=d.top_flow ⟨((),ray (0: B)),trivial,trivial⟩ h
    (hopf_power isOpen_univ hd)
  have hv:=hs.equiv (ha:=punct_open B) (insert_unit (punct_open B))
    (secondH isOpen_univ (punct_open B)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let l:=(insert_unit (isOpen_univ (X:=CPt B))).comp (secondH ho isOpen_univ)
  let j:=(insert_unit (punct_open B)).comp (secondH ho (punct_open B))
  have ht:=hz.nat d.toDta l j (g:=hopfR) rfl
  rw [map_pow,act_cls l d.cy] at ht
  have hp:=hv.2 ho
  rw [act_comp] at hp
  have hc: ProjD r (firstH ho isOpen_univ) (hopf_exact ho) (act j z):=⟨ht,hp⟩
  exact hc.basis n
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open InnerProductSpace
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {v: X → V} {w: X → W} {x: X} {O U: Set X} {N: Set Y}
  {a b: X → ℂ}
def StepR (x: X) (v: X → V) (a: X → ℂ):=
  v x ≠ 0 ∧ (∀ᶠ y in 𝓝 x,a y ≠ 0) ∧ ContinuousAt (fun y ↦ (a y)⁻¹ • v y) x
def LineR (O: Set X) (v: X → V):=∀ x ∈ O,∃ a,StepR x v a
abbrev pairingR (v: X → V): X × X → ℂ:=fun p ↦ rat (v p.1) (v p.2)
def firstR (O: Set X) (v: X → V):=curl O (pairingR v)
lemma StepR.gauge (h: StepR x v a): Gauge x (pairingR v) a:=by
  refine gauge_frame h.1 h.2.2 ?_
  filter_upwards [h.2.1] with y hy using ⟨(smul_inv_smul₀ hy _).symm,hy⟩
lemma StepR.pull {f: Y → X} {y: Y} (h: StepR (f y) v a) (hf: ContinuousAt f y):
    StepR y (v ∘ f) (a ∘ f):=
  ⟨h.1,hf.eventually h.2.1,h.2.2.comp hf⟩
lemma StepR.map {T: X → V →L[ℂ] W} (h: StepR x v a) (ht: ContinuousAt T x)
    (hne: T x (v x) ≠ 0): StepR x (fun y ↦ T y (v y)) a:=by
  refine ⟨hne,h.2.1,?_⟩
  simpa only [map_smul] using ht.clm_apply h.2.2
lemma StepR.eventually (h: StepR x v a): ∀ᶠ y in 𝓝 x,v y ≠ 0:=by
  filter_upwards [h.2.2.eventually_ne (smul_ne_zero (inv_ne_zero h.2.1.self_of_nhds)
    h.1)] with y hy
  exact fun e ↦ hy (by rw [e,smul_zero])
lemma StepR.ratio (h: StepR x v a) (k: StepR x w a):
    Gauge x (pairingR v / pairingR w) (fun _ ↦ 1):=by
  have e:=(h.gauge.div k.gauge).2
  refine ⟨Eventually.of_forall (fun _ ↦ one_ne_zero),e.congr' ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually h.2.1,
    continuous_snd.continuousAt.eventually h.2.1] with p h1 h2
  simp only [Pi.div_apply,div_self h1,div_self h2]
lemma LineR.flat (h: LineR O v): Flat O (pairingR v):=by
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  exact ha.gauge.twist
lemma LineR.pure (h: LineR O v): pureH 2 (firstR O v):=h.flat.pure
lemma LineR.ne (h: LineR O v) (hx: x ∈ O): v x ≠ 0:=(h x hx).choose_spec.1
lemma LineR.sub (h: LineR O v) (hu: U ⊆ O): LineR U v:=
  fun _ hx ↦ h _ (hu hx)
lemma LineR.pull {f: Y → X} (h: LineR O v) (hf: Arrow N O f):
    LineR N (v ∘ f):=by
  intro y hy
  obtain ⟨a,ha⟩:=h _ (hf.maps hy)
  exact ⟨_,ha.pull (f:=f) (hf.cont.continuousAt (hf.src.mem_nhds hy))⟩
lemma firstR_pull {f: Y → X} (h: LineR O v) (hf: Arrow N O f):
    act hf (firstR O v) = firstR N (v ∘ f):=act_curl h.flat hf
lemma firstR_res (h: LineR O v) (hu: IsOpen U) (hi: U ⊆ O):
    res hu hi (firstR O v) = firstR U v:=res_cls hu hi h.flat.cyc
lemma firstR_eq (h: LineR O v) (k: ∀ x ∈ O,∀ a,StepR x v a → StepR x w a):
    firstR O v = firstR O w:=by
  have l: ∀ x ∈ O,∃ a,StepR x v a ∧ StepR x w a:=by
    intro x hx
    obtain ⟨a,ha⟩:=h x hx
    exact ⟨a,ha,k x hx a ha⟩
  apply curl_compare h.flat (LineR.flat (v:=w) fun x hx ↦ ⟨_,(l x hx).choose_spec.2⟩)
  intro x hx
  obtain ⟨a,ha,hb⟩:=l x hx
  exact ha.ratio hb
lemma firstR_cont (hv: ContinuousOn v O) (ho: IsOpen O) (hn: ∀ x ∈ O,v x ≠ 0):
    firstR O v = 0:=by
  refine curl_zero (v:=fun _ ↦ 1) fun x hx ↦ StepR.gauge ⟨hn _ hx,?_,?_⟩
  · exact Eventually.of_forall (fun _ ↦ one_ne_zero)
  · simpa using hv.continuousAt (ho.mem_nhds hx)
lemma LineR.map {T: X → V →L[ℂ] W} (h: LineR O v) (ho: IsOpen O)
    (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    LineR O (fun y ↦ T y (v y)):=by
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  exact ⟨_,ha.map (ht.continuousAt (ho.mem_nhds hx)) (hne _ hx)⟩
lemma firstR_map {T: X → V →L[ℂ] W} (h: LineR O v) (ho: IsOpen O)
    (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    firstR O v = firstR O (fun y ↦ T y (v y)):=
  firstR_eq h fun x hx _ ha ↦ ha.map (ht.continuousAt (ho.mem_nhds hx)) (hne _ hx)
lemma rep_line: LineR (univ: Set (CPt V)) rep:=by
  intro p _
  have hp: p ∈ region (innerSL ℂ (rep p)):=inner_self_ne_zero.mpr (rep_ne _)
  exact ⟨_,rep_ne _,(unitR_gauge hp).1,(unitR_cont hp).1⟩
variable [Nontrivial V]
lemma StepR.ray_cont (h: StepR x v a): ContinuousAt (ray ∘ v) x:=by
  have hn:=smul_ne_zero (inv_ne_zero h.2.1.self_of_nhds) h.1
  apply ((MO362233Gauss.ray_cont hn).comp (x:=x) (f:=fun y ↦ (a y)⁻¹ • v y) h.2.2).congr
  filter_upwards [h.2.1,h.eventually] with y hy ey using ray_smul (inv_ne_zero hy) ey
lemma LineR.ray (h: LineR O v) (ho: IsOpen O): Arrow O univ (ray ∘ v):=
  ⟨ho,fun x hx ↦ (h x hx).choose_spec.ray_cont.continuousWithinAt,mapsTo_univ _ _⟩
lemma firstR_ray (h: LineR O v) (ho: IsOpen O):
    firstR O v = firstR O (rep ∘ ray ∘ v):=by
  apply curl_compare h.flat (rep_line.pull (h.ray ho)).flat (v:=scalarR ∘ v)
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  have hc: StepR x (rep ∘ ray ∘ v) (fun y ↦ a y / scalarR (v y)):=by
    refine ⟨rep_ne _,?_,ha.2.2.congr ?_⟩
    · filter_upwards [ha.2.1,ha.eventually] with y hy ey using div_ne_zero hy (scalarR_ne ey)
    filter_upwards [ha.eventually] with y ey
    simp only [comp_apply,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm (scalarR _),← smul_smul,scalarR_eq ey]
  have he:=ha.gauge.div hc.gauge
  refine ⟨ha.eventually.mono fun _ hy ↦ scalarR_ne hy,he.2.congr' ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ha.2.1,
    continuous_snd.continuousAt.eventually ha.2.1] with p h1 h2
  simp only [Pi.div_apply,div_div_cancel₀ h1,div_div_cancel₀ h2,comp_apply]
lemma firstR_pull_ray (h: LineR O v) (ho: IsOpen O):
    act (h.ray ho) (firstR univ rep) = firstR O v:=
  (firstR_pull rep_line _).trans (firstR_ray h ho).symm
lemma rep_ray_fix {L: V →L[ℂ] V} {z: V} (hn: z ≠ 0) (he: L z = z):
    L (rep (ray z)) = rep (ray z):=by
  apply smul_right_injective _ (scalarR_ne hn)
  dsimp only
  rw [← map_smul,scalarR_eq hn,he]
lemma ray_map_ray [Nontrivial W] (T: V →L[ℂ] W) {z: V} (hn: z ≠ 0) (ht: T z ≠ 0):
    ray (T (rep (ray z))) = ray (T z):=by
  have e: scalarR z • T (rep (ray z)) = T z:=by rw [← map_smul,scalarR_eq hn]
  have h: T (rep (ray z)) ≠ 0:=fun hz ↦ ht (by rw [← e,hz,smul_zero])
  exact (ray_smul (scalarR_ne hn) h).symm.trans (congrArg ray e)
lemma LineR.open_map {T: X → V →L[ℂ] W} (h: LineR O v) (ho: IsOpen O)
    (ht: ContinuousOn T O): IsOpen {x ∈ O | T x (v x) ≠ 0}:=by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨a,ha⟩:=h x hx.1
  exact inter_mem (ho.mem_nhds hx.1) ((ha.map (ht.continuousAt (ho.mem_nhds hx.1)) hx.2).eventually)
lemma LineR.nonzero [Nontrivial W] {T: X → V →L[ℂ] W} (h: LineR O v)
    (ho: IsOpen O) (ht: ContinuousOn T O) (hne: ∀ x ∈ O,T x (v x) ≠ 0):
    Arrow O univ (MO362233Gauss.ray ∘ fun x ↦ T x (v x)) ∧
    firstR O v = firstR O (rep ∘ MO362233Gauss.ray ∘ fun x ↦ T x (v x)):=
  ⟨(h.map ho ht hne).ray ho,(firstR_map h ho ht hne).trans (firstR_ray (h.map ho ht hne) ho)⟩
lemma LineR.comp {f: Y → X} (h: LineR univ v) (hf: Continuous f):
    LineR univ (v ∘ f):=h.pull (Arrow.all hf)
def oneR (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]:=
  firstR (univ: Set (CPt V)) rep
lemma oneR_pure: pureH 2 (oneR V):=rep_line.pure
lemma pull_oneR {f: X → CPt V} (hf: Arrow O univ f):
    act hf (oneR V) = firstR O (rep ∘ f):=firstR_pull rep_line hf
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X: Type} [TopologicalSpace X] {O U: Set X} {r: ℕ}
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
abbrev ProjR (P: X → V →L[ℂ] V):=
  {z: X × CPt V // P z.1 (rep z.2) = rep z.2}
def baseR (P: X → V →L[ℂ] V) (p: ProjR P):=p.val.1
def tautR (P: X → V →L[ℂ] V) (p: ProjR P):=rep p.val.2
def xiR (P: X → V →L[ℂ] V):=firstR univ (tautR P)
lemma baseR_cont (P: X → V →L[ℂ] V): Continuous (baseR P):=
  continuous_subtype_val.fst
variable [Nontrivial V]
lemma tautR_line (P: X → V →L[ℂ] V): LineR univ (tautR P):=
  rep_line.comp continuous_subtype_val.snd
lemma xiR_pure (P: X → V →L[ℂ] V): pureH 2 (xiR P):=(tautR_line P).pure
structure FrameR (P: X → V →L[ℂ] V) (O: Set X)
    (A: X → V →L[ℂ] W) (T: X → W →L[ℂ] V): Prop where
  opn: IsOpen O
  ca: ContinuousOn A O
  ct: ContinuousOn T O
  at_id: ∀ x ∈ O,∀ z,A x (T x z) = z
  ta: ∀ x ∈ O,∀ z,T x (A x z) = P x z
namespace FrameR
variable {P: X → V →L[ℂ] V} {A: X → V →L[ℂ] W} {T: X → W →L[ℂ] V}
variable (h: FrameR P O A T)
include h
lemma sub (hu: IsOpen U) (hi: U ⊆ O): FrameR P U A T:=
  ⟨hu,h.ca.mono hi,h.ct.mono hi,fun x hx ↦ h.at_id x (hi hx),fun x hx ↦ h.ta x (hi hx)⟩
lemma embed (x: X) (hx: x ∈ O) {v: W} (hv: v ≠ 0): T x v ≠ 0:=by
  intro e
  apply hv
  rw [← h.at_id x hx v,e,map_zero]
lemma fix (x: X) (hx: x ∈ O) (v: W): P x (T x v) = T x v:=by
  rw [← h.ta x hx,h.at_id x hx]
lemma read (p: ProjR P) (hp: baseR P p ∈ O):
    A (baseR P p) (tautR P p) ≠ 0:=by
  have e:=(h.ta _ hp (tautR P p)).trans p.property
  intro he
  exact rep_ne p.val.2 (e.symm.trans (by rw [he,map_zero]))
variable [Nontrivial W]
omit h in
def coord (P: X → V →L[ℂ] V) (A: X → V →L[ℂ] W) (p: ProjR P):=
  (baseR P p,ray (A (baseR P p) (tautR P p)))
lemma chart: Arrow (baseR P ⁻¹' O) (O ×ˢ univ) (coord P A):=by
  refine ⟨h.opn.preimage (baseR_cont P),?_,fun _ hx ↦ ⟨hx,trivial⟩⟩
  have hb:=Arrow.pre (baseR_cont P) h.opn
  exact hb.cont.prodMk (((tautR_line P).sub (subset_univ _)).map hb.src
    (h.ca.comp hb.cont hb.maps) h.read |>.ray hb.src).cont
lemma coord_arrow: act h.chart (curl _ kernelR) =
    res (h.opn.preimage (baseR_cont P)) (subset_univ _) (xiR P):=by
  have hb:=Arrow.pre (baseR_cont P) h.opn
  have hc:=((tautR_line P).sub (subset_univ _)).nonzero hb.src
    (h.ca.comp hb.cont hb.maps) h.read
  unfold xiR
  rw [firstR_res (tautR_line P),hc.2]
  exact firstR_pull (rep_line.pull (secondH h.opn isOpen_univ)) _
lemma back (ho: O.Nonempty): ∃ g,Arrow (O ×ˢ univ) (baseR P ⁻¹' O) g ∧
    EqOn (g ∘ coord P A) id (baseR P ⁻¹' O) ∧
    EqOn (coord P A ∘ g) id (O ×ˢ univ):=by
  classical
  let D:=O ×ˢ (univ: Set (CPt W))
  let b (z: X × CPt W):=T z.1 (rep z.2)
  have hn: ∀ z ∈ D,b z ≠ 0:=fun z hz ↦ h.embed _ hz.1 (rep_ne _)
  let f (z: X × CPt W):=(z.1,ray (b z))
  let l (z: X × CPt W) (hz: z ∈ D): ProjR P:=
    ⟨f z,rep_ray_fix (hn _ hz) (h.fix _ hz.1 _)⟩
  obtain ⟨x,hx⟩:=ho
  let g z:=if hz: z ∈ D then l z hz else l (x,ray 0) ⟨hx,trivial⟩
  have eq: ∀ z,∀ hz: z ∈ D,g z = l z hz:=fun z hz ↦ dif_pos hz
  refine ⟨g,⟨h.opn.prod isOpen_univ,?_,?_⟩,?_,?_⟩
  · have hf:=firstH h.opn (isOpen_univ (X:=CPt W))
    have hc:=((rep_line.pull (secondH h.opn isOpen_univ)).map hf.src
      (h.ct.comp hf.cont hf.maps) hn).ray hf.src
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (hf.cont.prodMk hc.cont).congr fun z hz ↦ by rw [comp_apply,eq z hz]; rfl
  · intro z hz
    rw [eq z hz]
    exact hz.1
  · intro p hp
    rw [comp_apply,eq _ (show coord P A p ∈ D from ⟨hp,trivial⟩)]
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have e:=(h.ta _ hp (tautR P p)).trans p.property
    change ray (T (baseR P p) (rep (ray (A (baseR P p) (tautR P p))))) = p.val.2
    rw [ray_map_ray _ (h.read _ hp) (e.symm ▸ rep_ne _),e,ray_rep]
  · intro z hz
    rw [comp_apply,eq _ hz]
    refine Prod.ext rfl ?_
    change ray (A z.1 (rep (ray (T z.1 (rep z.2))))) = z.2
    rw [ray_map_ray _ (hn _ hz) (by rw [h.at_id _ hz.1]; exact rep_ne _),
      h.at_id _ hz.1,ray_rep]
variable [TopologicalSpace.MetrizableSpace X] [FiniteDimensional ℂ W]
lemma overR (hd: Module.finrank ℂ W = r+1) (n: ℕ):
    Over n (pwt r) (baseR_cont P) (fun i ↦ xiR P ^ i.val) O:=by
  intro U hu hi
  by_cases e: U.Nonempty
  · have k:=h.sub hu hi
    obtain ⟨g,hg,he,he'⟩:=k.back e
    have m:=PB.change _ (Arrow.pre (baseR_cont P) hu) k.chart
      (act_equiv _ hg he he') (fun _ _ ↦ rfl) (ray_basis hu hd n)
    rw [k.coord_arrow] at m
    simpa only [map_pow] using! m
  rw [not_nonempty_iff_eq_empty] at e
  subst U
  intro p hp y _
  refine ⟨fun _ ↦ 0,⟨fun i ↦ .inr rfl,?_⟩,fun x _ ↦ funext fun i ↦ H_empty (x i)⟩
  simp only [exH,map_zero,zero_mul,Finset.sum_const_zero]
  exact (H_empty y).symm
end FrameR
variable {P: X → V →L[ℂ] V}
def ChartsR (P: X → V →L[ℂ] V) (W: Type) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W]:=
  ∃ (ι: Type) (D: ι → Set X) (s: Finset ι),univ ⊆ ⋃ i ∈ s,D i ∧
    ∀ i,∃ (A: X → V →L[ℂ] W),∃ T,FrameR P (D i) A T
lemma ChartsR.basis [TopologicalSpace.MetrizableSpace X] [Nontrivial W]
    [FiniteDimensional ℂ W] (h: ChartsR P W) (hd: Module.finrank ℂ W = r+1)
    (n: ℕ): PB n r (Arrow.all (baseR_cont P)) (xiR P):=by
  obtain ⟨ι,D,s,hs,he⟩:=h
  choose A T ht using he
  exact hb_cover (w:=pwt r) (fun i ↦ (xiR_pure P).pow i.val) D
    (fun i ↦ (ht i).opn) (fun i ↦ (ht i).overR hd n) s hs
lemma ChartsR.pull {Y: Type} [TopologicalSpace Y] (h: ChartsR P W)
    {f: Y → X} (hf: Continuous f): ChartsR (P ∘ f) W:=by
  obtain ⟨ι,D,s,hs,he⟩:=h
  refine ⟨ι,fun i ↦ f ⁻¹' D i,s,fun y _ ↦ ?_,fun i ↦ ?_⟩
  · obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (hs (mem_univ (f y)))
    exact mem_iUnion₂.mpr ⟨i,hi,hy⟩
  obtain ⟨A,T,k⟩:=he i
  have l:=Arrow.pre hf k.opn
  exact ⟨A ∘ f,T ∘ f,l.src,k.ca.comp l.cont l.maps,k.ct.comp l.cont l.maps,
    fun _ hx ↦ k.at_id _ hx,fun _ hx ↦ k.ta _ hx⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] {r: ℕ}
section
variable {K V W: Type} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    [FiniteDimensional K V] [NormedAddCommGroup W] [InnerProductSpace K W]
    [FiniteDimensional K W]
lemma inj_of_rk {T: W →L[K] V} (h: finrank K T.range = finrank K W):
    Injective T:=by
  apply (LinearMap.ker_eq_bot (f:=T.toLinearMap)).mp
  apply Submodule.finrank_eq_zero.mp
  have h':=T.toLinearMap.finrank_range_add_finrank_ker
  rw [← h] at h'
  exact Nat.add_left_cancel (h'.trans (Nat.add_zero _).symm)
def choicesR (K V W: Type) [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    [FiniteDimensional K V] [NormedAddCommGroup W] [InnerProductSpace K W]
    [FiniteDimensional K W] (i: Fin (finrank K W) → Fin (finrank K V)): W →L[K] V:=
  ((finBasis K W).constr K (finBasis K V ∘ i)).toContinuousLinearMap
lemma choices_inj (P: V →L[K] V) (h: finrank K P.range = finrank K W):
    ∃ i,Injective (P ∘L choicesR K V W i):=by
  let s:=P '' range (finBasis K V)
  have e: Submodule.span K s = P.range:=by
    rw [show s = P.toLinearMap '' range (finBasis K V) from rfl,← Submodule.map_span,
      Basis.span_eq,← LinearMap.range_eq_map]
  obtain ⟨f,hf,hs,_⟩:=Submodule.exists_fun_fin_finrank_span_eq K s
  have hr: finrank K W = finrank K (Submodule.span K s):=by rw [e,h]
  let u:=finCongr hr
  have hm (j: Fin (finrank K W)): ∃ k,P (finBasis K V k) = f (u j):=by
    obtain ⟨_,⟨k,rfl⟩,he⟩:=hf (u j)
    exact ⟨k,he⟩
  choose i hi using hm
  refine ⟨i,inj_of_rk ?_⟩
  have d: (P ∘L choicesR K V W i).toLinearMap =
      (finBasis K W).constr K (f ∘ u):=by
    apply (finBasis K W).ext
    intro j
    change P ((finBasis K W).constr K (finBasis K V ∘ i) _) = _
    rw [Basis.constr_basis,Basis.constr_basis]
    exact hi j
  change finrank K (LinearMap.range (P ∘L choicesR K V W i).toLinearMap) = _
  rw [d,Basis.constr_range,range_comp,u.surjective.range_eq,image_univ,hs,e,h]
variable [CompleteSpace V] [CompleteSpace W]
def backR (T: W →L[K] V):=
  ((ContinuousLinearMap.adjoint T) ∘L T).inverse ∘L ContinuousLinearMap.adjoint T
lemma gramR {T: W →L[K] V} (h: Injective T):
    ((ContinuousLinearMap.adjoint T) ∘L T).IsInvertible:=by
  let A:=ContinuousLinearMap.adjoint T ∘L T
  have hi: Injective A.toLinearMap:=T.adjoint_comp_self_injective_iff.mpr h
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)),rfl⟩
lemma backR_cont {T: W →L[K] V} (h: Injective T): ContinuousAt backR T:=by
  have hc: Continuous (ContinuousLinearMap.adjoint (𝕜:=K) (E:=W) (F:=V)):=
    ContinuousLinearMap.adjoint.continuous
  exact ((gramR h).contDiffAt_map_inverse (n:=0) |>.continuousAt.comp (f:=fun A ↦
    ContinuousLinearMap.adjoint A ∘L A) (hc.clm_comp continuous_id).continuousAt).clm_comp hc.continuousAt
lemma backR_left {T: W →L[K] V} (h: Injective T) (w: W): backR T (T w) = w:=by
  exact congrArg (fun f: W →L[K] W ↦ f w) (gramR h).inverse_comp_self
lemma choices_eq {P: V →L[K] V} (hd: finrank K P.range = finrank K W)
    {T: W →L[K] V} (hi: Injective T) (he: ∀ w,P (T w) = T w) (v: V):
    T (backR T (P v)) = P v:=by
  have e: T.range = P.range:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w,rfl⟩
      exact ⟨T w,he w⟩
    · exact (LinearMap.finrank_range_of_inj (f:=T.toLinearMap) hi).trans hd.symm
  have hm: P v ∈ T.range:=e.symm ▸ (show P v ∈ P.range from ⟨v,rfl⟩)
  obtain ⟨w,hw⟩:=hm
  rw [← show T w = P v from hw,backR_left hi]
lemma charts_inj (P: X → V →L[K] V) (hp: Continuous P)
    (he: ∀ x v,P x (P x v) = P x v) (hd: ∀ x,finrank K (P x).range = finrank K W):
    ∃ (ι: Type) (_: Fintype ι) (O: ι → Set X),univ ⊆ ⋃ i,O i ∧
      ∀ i,IsOpen (O i) ∧ ∃ (A: X → V →L[K] W) (T: X → W →L[K] V),
        ContinuousOn A (O i) ∧ Continuous T ∧
        (∀ x ∈ O i,∀ z,A x (T x z) = z) ∧ (∀ x ∈ O i,∀ z,T x (A x z) = P x z):=by
  let ι:=Fin (finrank K W) → Fin (finrank K V)
  let T (i: ι) (x: X):=P x ∘L choicesR K V W i
  let O i:={x | Injective (T i x)}
  refine ⟨ι,inferInstance,O,fun x _ ↦ mem_iUnion.mpr (choices_inj (P x) (hd x)),fun i ↦ ?_⟩
  have ht: Continuous (T i):=hp.clm_comp continuous_const
  refine ⟨ContinuousLinearMap.isOpen_injective.preimage ht,fun x ↦ backR (T i x) ∘L P x,
    T i,?_,ht,?_,?_⟩
  · intro x hx
    exact (((backR_cont hx).comp (ht.continuousAt (x:=x))).clm_comp
      hp.continuousAt).continuousWithinAt
  · intro x hx z
    have h: P x (T i x z) = T i x z:=he x _
    rw [ContinuousLinearMap.comp_apply,h,backR_left hx]
  · intro x hx z
    exact choices_eq (hd x) hx (fun _ ↦ he x _) z
end
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {P: X → V →L[ℂ] V}
structure Bdl (P: X → V →L[ℂ] V) (r: ℕ): Prop where
  cont: Continuous P
  idem: ∀ x v,P x (P x v) = P x v
  rk: ∀ x,finrank ℂ (P x).range = r
lemma Bdl.pull {Y: Type} [TopologicalSpace Y] (h: Bdl P r)
    {f: Y → X} (hf: Continuous f): Bdl (P ∘ f) r:=
  ⟨h.cont.comp hf,fun x ↦ h.idem _,fun x ↦ h.rk _⟩
lemma Bdl.charts (h: Bdl P r) (hd: finrank ℂ W = r): ChartsR P W:=by
  obtain ⟨ι,_,O,ho,hf⟩:=charts_inj P h.cont h.idem (fun x ↦ (h.rk x).trans hd.symm)
  refine ⟨ι,O,Finset.univ,fun x hx ↦ ?_,fun i ↦ ?_⟩
  · simpa only [Finset.mem_univ,iUnion_true] using ho hx
  obtain ⟨hi,A,T,ha,ht,hat,hta⟩:=hf i
  exact ⟨A,T,hi,ha,ht.continuousOn,hat,hta⟩
lemma Bdl.fix (h: Bdl P r) (x: X) (v: V): v ∈ (P x).range ↔ P x v = v:=by
  constructor
  · rintro ⟨w,rfl⟩
    exact h.idem x w
  · exact fun e ↦ ⟨v,e⟩
lemma Bdl.trivial: Bdl (fun _: X ↦ ContinuousLinearMap.id ℂ V) (finrank ℂ V):=
  ⟨continuous_const,fun _ _ ↦ rfl,
    fun _ ↦ LinearMap.finrank_range_of_inj (f:=LinearMap.id) injective_id⟩
abbrev CSpace (n: ℕ):=EuclideanSpace ℂ (Fin n)
lemma bdim (n: ℕ): finrank ℂ (CSpace n) = n:=by simp [CSpace]
lemma Bdl.covers (h: Bdl P r): ChartsR P (CSpace r):=h.charts (bdim r)
variable [TopologicalSpace.MetrizableSpace X] [Nontrivial V]
lemma Bdl.basis (h: Bdl P (r+1)) (n: ℕ):
    PB n r (Arrow.all (baseR_cont P)) (xiR P):=
  h.covers.basis (bdim _) n
lemma Bdl.inject (h: Bdl P (r+1)) {x: H (univ: Set X)} {p: ℕ} (hx: pureH p x)
    (e: act (Arrow.all (baseR_cont P)) x = 0): x = 0:=by
  exact (h.basis p).inject (i:=0) (by omega) hx (by omega) (by simp [e])
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {O: Set X} {U: Set Y} {p q: ℕ}
lemma projH_ext {x y: H O} (h: ∀ n,projH n x = projH n y): x = y:=by
  change (x: DirectSum ℕ fun i ↦ ↥(piece O i)) = y
  apply DFinsupp.ext
  intro n
  have h':=congrArg (fun z: DirectSum ℕ (fun i ↦ ↥(piece O i)) ↦ z n) (h n)
  unfold projH at h'
  erw [LinearMap.comp_apply,LinearMap.comp_apply] at h'
  simp at h'
  exact h'
lemma projH_mul {x: H O} (hx: pureH q x) (y: H O) (n: ℕ):
    projH n (y*x) = (if q ≤ n then projH (n-q) y else 0) * x:=by
  induction y using cls_ind with
  | h0 => simp
  | ha u v hu hv => rw [add_mul,map_add,hu,hv]; split <;> simp [add_mul]
  | @hp p a ha =>
    have h: pureH p (cls O a):=⟨a,ha,rfl⟩
    rw [(h.mul hx rfl).proj,h.proj]
    split_ifs <;> first | rfl | omega | rw [zero_mul]
lemma HB.linear {ι: Type} [Fintype ι] {w: ι → ℕ} {f: Y → X} {hf: Arrow U O f}
    {b: ι → H U} (hh: ∀ n,HB n w hf b) (hb: ∀ i,pureH (w i) (b i))
    {x: ι → H O} (he: exH hf b x = 0): ∀ i,x i = 0:=by
  intro i
  apply projH_ext
  intro n
  let m:=n+w i
  let y j:=if w j ≤ m then projH (m-w j) (x j) else 0
  have hy (j: ι): Grade (w j) m (y j):=by
    unfold y
    split
    · exact .inl ⟨_,by omega,projH_pure _ _⟩
    exact .inr rfl
  have ey: exH hf b y = 0:=by
    have h:=congrArg (projH m) he
    unfold exH at *
    rw [map_sum,map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
    rw [projH_mul (hb j)]
    unfold y
    split <;> simp only [act_proj,map_zero]
  have e:=(hh m).zero le_rfl hy ey i
  simpa [y,m] using e
def evenAlg (X: Type) [TopologicalSpace X]: Subalgebra ℝ (H (univ: Set X)):=
  Algebra.adjoin ℝ {x | ∃ n,pureH (2*(n+1)) x}
abbrev EH (X: Type) [TopologicalSpace X]:=↥(evenAlg X)
instance (X: Type) [TopologicalSpace X]: IsMulCommutative (EH X):=by
  apply Algebra.isMulCommutative_adjoin
  rintro x ⟨n,hx⟩ y _
  exact (positive_comm hx (even_two.mul_right _) (by omega) y).eq
instance (X: Type) [TopologicalSpace X]: CommRing (EH X) where
  mul_comm _ _:=mul_comm' _ _
def evn {x: H (univ: Set X)} {n: ℕ} (hx: pureH (2*(n+1)) x): EH X:=
  ⟨x,Algebra.subset_adjoin (show x ∈ {x | ∃ n,pureH (2*(n+1)) x} from ⟨n,hx⟩)⟩
def incE (X: Type) [TopologicalSpace X]: EH X →ₐ[ℝ] H (univ: Set X):=(evenAlg X).val
lemma incE_inj (X: Type) [TopologicalSpace X]: Injective (incE X):=Subtype.val_injective
lemma act_even {f: Y → X} (hf: Continuous f):
    evenAlg X ≤ (evenAlg Y).comap (act (Arrow.all hf)):=by
  apply Algebra.adjoin_le
  rintro x ⟨n,hx⟩
  exact (evn (hx.act (Arrow.all hf))).property
def eact {f: Y → X} (hf: Continuous f): EH X →ₐ[ℝ] EH Y:=
  ((act (Arrow.all hf)).comp (incE X)).codRestrict (evenAlg Y) fun x ↦ act_even hf x.property
lemma incE_act {f: Y → X} (hf: Continuous f) (x: EH X):
    incE Y (eact hf x) = act (Arrow.all hf) (incE X x):=rfl
lemma incE_evn {x: H (univ: Set X)} {n: ℕ} (hx: pureH (2*(n+1)) x):
    incE X (evn hx) = x:=rfl
lemma eact_comp {f: Y → X} {g: Z → Y} (hf: Continuous f) (hg: Continuous g)
    (x: EH X): eact hg (eact hf x) = eact (hf.comp hg) x:=
  incE_inj _ (act_comp (Arrow.all hf) (Arrow.all hg) _)
lemma eact_id (x: EH X): eact continuous_id x = x:=
  incE_inj _ (act_id (Arrow.all continuous_id) (fun _ _ ↦ rfl) _)
lemma eact_congr {f g: Y → X} (hf: Continuous f) (hg: Continuous g) (he: ∀ y,f y = g y)
    (x: EH X): eact hf x = eact hg x:=by cases funext he; rfl
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] {r: ℕ} {P: X → V →L[ℂ] V}
def epR (P: X → V →L[ℂ] V):=eact (baseR_cont P)
def exi (P: X → V →L[ℂ] V): EH (ProjR P):=evn (n:=0) (xiR_pure P)
lemma incE_xi (P: X → V →L[ℂ] V): incE _ (exi P) = xiR P:=rfl
lemma incE_pr (P: X → V →L[ℂ] V) (x: EH X):
    incE _ (epR P x) = act (Arrow.all (baseR_cont P)) (incE X x):=rfl
variable [TopologicalSpace.MetrizableSpace X]
lemma Bdl.linear (h: Bdl P r) {x: Fin r → EH X}
    (he: ∑ i: Fin r,epR P (x i) * exi P ^ i.val = 0) (i: Fin r): x i = 0:=by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    apply incE_inj
    rw [map_zero]
    refine HB.linear (x:=fun i ↦ incE X (x i)) h.basis
      (fun i ↦ (xiR_pure P).pow i.val) ?_ i
    have hh:=congrArg (incE _) he
    simpa only [exH,map_sum,map_mul,map_pow,map_zero,incE_pr,incE_xi] using hh
def RelationR (P: X → V →L[ℂ] V) (a: Fin r → EH X): Prop:=
  ∑ i: Fin r,epR P (a i) * exi P ^ i.val = exi P ^ r
lemma Bdl.unique (h: Bdl P r) {a b: Fin r → EH X}
    (ha: RelationR P a) (hb: RelationR P b): a = b:=by
  funext i
  apply sub_eq_zero.mp
  apply h.linear (x:=fun j ↦ a j - b j) _ i
  simp only [map_sub,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (ha.trans hb.symm)
lemma Bdl.expand (h: Bdl P (r+1)): ∃ a: Fin (r+1) → EH X,RelationR P a ∧
    ∀ i,pureH (2*(r+1-i.val)) (incE _ (a i)):=by
  obtain ⟨x,⟨hx,he⟩,_⟩:=h.basis _ le_rfl ((xiR_pure P).pow (r+1))
  have ha (i: Fin (r+1)): pureH (2*((r-i.val)+1)) (x i):=by
    have hu:=hx i
    unfold pwt at hu
    rw [show 2*(r-i.val+1)=2*(r+1)-2*i.val by omega]
    exact hu.of_le (by omega)
  let a i:=evn (ha i)
  refine ⟨a,?_,fun i ↦ ?_⟩
  · unfold RelationR
    apply incE_inj
    simp only [map_sum,map_mul,map_pow,incE_pr,incE_xi,a,incE_evn]
    exact he
  · rw [show r+1-i.val=r-i.val+1 by omega]
    exact ha i
def Bdl.coefs (h: Bdl P (r+1)):=h.expand.choose
lemma Bdl.rel (h: Bdl P (r+1)): RelationR P h.coefs:=h.expand.choose_spec.1
lemma Bdl.coefs_pure (h: Bdl P (r+1)) (i: Fin (r+1)):
    pureH (2*(r+1-i.val)) (incE _ (h.coefs i)):=h.expand.choose_spec.2 _
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Polynomial
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
variable {P: X → V →L[ℂ] V} {Q: Y → W →L[ℂ] W} {r: ℕ}
lemma RelationR.act {f: Y → X} (hf: Continuous f) {z: ProjR Q → ProjR P}
    (hz: Continuous z) (he: ∀ p,baseR P (z p) = f (baseR Q p))
    (hx: eact hz (exi P) = exi Q)
    {a: Fin r → EH X} (ha: RelationR P a): RelationR Q (eact hf ∘ a):=by
  have hm (x: EH X): eact hz (epR P x) = epR Q (eact hf x):=by
    unfold epR
    rw [eact_comp,eact_comp]
    exact eact_congr _ _ he _
  unfold RelationR at *
  simpa only [map_sum,map_mul,hm,map_pow,hx,comp_apply] using congrArg (eact hz) ha
def Bdl.charR (h: Bdl P (r+1)): Polynomial (EH X):=
  Polynomial.X^(r+1) - ∑ i: Fin (r+1),C (h.coefs i) * Polynomial.X ^ i.val
lemma Bdl.charR_act (h: Bdl P (r+1)) (k: Bdl Q (r+1)) {f: Y → X}
    (hf: Continuous f) {z: ProjR Q → ProjR P}
    (hz: Continuous z) (he: ∀ p,baseR P (z p) = f (baseR Q p))
    (hx: eact hz (exi P) = exi Q):
    h.charR.map (eact hf).toRingHom = k.charR:=by
  have hm:=k.unique k.rel (RelationR.act hf hz he hx h.rel)
  simp only [charR,hm,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,comp_apply]
  rfl
lemma Bdl.charR_pull (h: Bdl P (r+1)) {f: Y → X} (hf: Continuous f):
    h.charR.map (eact hf).toRingHom = (h.pull hf).charR:=by
  let z: ProjR (P ∘ f) → ProjR P:=fun p ↦ ⟨(f p.val.1,p.val.2),p.property⟩
  have hz: Continuous z:=by unfold z; fun_prop
  apply h.charR_act _ hf hz (fun _ ↦ rfl)
  apply incE_inj
  rw [incE_act,incE_xi,incE_xi]
  exact firstR_pull (tautR_line P) _
section Algebra
variable {R S: Type} [CommRing R] [CommRing S]
def linProd (l: List R):=(l.map fun x ↦ Polynomial.X - C x).prod
lemma linProd_nil: linProd ([]: List R) = 1:=rfl
lemma linProd_cons (l: List R) (x: R):
    linProd (x :: l) = (Polynomial.X - C x) * linProd l:=rfl
lemma linProd_monic (l: List R): (linProd l).Monic:=by
  induction l with
  | nil => exact monic_one
  | cons x l ih => exact (monic_X_sub_C x).mul ih
lemma linProd_deg [Nontrivial R] (l: List R): (linProd l).natDegree = l.length:=by
  induction l with
  | nil => simp [linProd_nil]
  | cons x l ih =>
    rw [linProd_cons,(monic_X_sub_C _).natDegree_mul (linProd_monic _),ih]
    simp [add_comm]
lemma linProd_eval (l: List R) (f: R →+* S) (t: S):
    eval₂ f t (linProd l) = (l.map fun x ↦ t - f x).prod:=by
  induction l <;> simp [linProd_cons,linProd_nil, *]
lemma monic_exp {p: Polynomial R} (hp: p.Monic) (he: p.natDegree = r):
    p = Polynomial.X ^ r - ∑ i: Fin r,C (-p.coeff i.val) * Polynomial.X ^ i.val:=by
  subst r
  conv => lhs; rw [p.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range,hp.coeff_natDegree]
  simp [add_comm]
end Algebra
lemma Bdl.charR_eq (h: Bdl P (r+1)) {p: Polynomial (EH X)}
    (hp: p.Monic) (he: p.natDegree = r+1)
    (ha: p.eval₂ (epR P).toRingHom (exi P) = 0): h.charR = p:=by
  let a: Fin (r+1) → EH X:=fun i ↦ -p.coeff i.val
  have hq:=monic_exp hp he
  rw [hq,Polynomial.eval₂_sub,Polynomial.eval₂_finsetSum,sub_eq_zero] at ha
  have hh: RelationR P a:=by
    simpa only [RelationR,a,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using ha.symm
  exact (congrArg (fun b: Fin (r+1) → EH X ↦ Polynomial.X^(r+1) -
    ∑ i: Fin (r+1),C (b i) * Polynomial.X ^ i.val) (h.unique h.rel hh)).trans hq.symm
lemma Bdl.charR_split (h: Bdl P (r+1)) {l: List (EH X)} (hl: l.length = r+1)
    (ha: (l.map fun x ↦ exi P - epR P x).prod = 0):
    h.charR = linProd l:=by
  cases subsingleton_or_nontrivial (EH X) with
  | inl hs => exact Subsingleton.elim _ _
  | inr hs =>
    apply h.charR_eq (linProd_monic _) ((linProd_deg _).trans hl)
    rw [linProd_eval]
    exact ha
def rootR {v: X → V} (h: LineR univ v): EH X:=evn (n:=0) h.pure
lemma rootR_act {v: X → V} (h: LineR univ v) {f: Y → X} (hf: Continuous f):
    eact hf (rootR h) = rootR (h.comp hf):=
  incE_inj _ (firstR_pull h (Arrow.all hf))
omit [TopologicalSpace.MetrizableSpace X] in
lemma firstR_span {O: Set X} {v w: X → V}
    (h: LineR O v) (k: LineR O w) (ho: IsOpen O) (e: ∀ x ∈ O,∃ a: ℂ,v x = a • w x):
    firstR O v = firstR O w:=by
  rw [← firstR_pull_ray h ho,← firstR_pull_ray k ho]
  apply act_congr
  intro x hx
  obtain ⟨a,ha⟩:=e _ hx
  have hn: a ≠ 0:=fun h0 ↦ h.ne hx (by rw [ha,h0,zero_smul])
  simp only [comp_apply,ha,ray_smul hn (k.ne hx)]
lemma Bdl.charR_lines (h: Bdl P (r+1)) {ι: Type} (l: List ι)
    (hl: l.length = r+1) {v: ι → X → W} (hv: ∀ i,LineR univ (v i))
    {T: ι → X → V →L[ℂ] W} (ht: ∀ i,Continuous (T i))
    (hs: ∀ i ∈ l,∀ x z,P x z = z → ∃ a: ℂ,T i x z = a • v i x)
    (hi: ∀ x z,P x z = z → z ≠ 0 → ∃ i ∈ l,T i x z ≠ 0):
    h.charR = linProd (l.map fun i ↦ rootR (hv i)):=by
  apply h.charR_split (by simpa)
  apply incE_inj
  let w:=tautR P
  let D i:=T i ∘ baseR P
  let O i:={p ∈ univ | D i p (w p) ≠ 0}
  have hd (i: ι):=(ht i).comp (baseR_cont P)
  simp only [map_list_prod,List.map_map,map_zero]
  refine cover_prod (p:=2) l O
    (fun i ↦ (tautR_line P).open_map isOpen_univ (hd i).continuousOn) _
    (fun i ↦ ?_) isOpen_univ ?_ ?_
  · simp only [comp_apply,map_sub,incE_xi,incE_pr,rootR,incE_evn]
    exact (xiR_pure P).sub ((hv i).pure.act _)
  · intro p hp
    obtain ⟨i,hi,he⟩:=hi (baseR P p) (w p) p.property (rep_ne _)
    exact mem_iUnion₂.mpr ⟨i,hi,hp,he⟩
  · intro i hi U hu hU hO
    have hn (p: ProjR P) (hp: p ∈ U): D i p (w p) ≠ 0:=(hO hp).2
    have hl:=(tautR_line P).sub hU
    simp only [comp_apply,map_sub,incE_xi,incE_pr,rootR,incE_evn,xiR,firstR_pull (hv i),
      firstR_res (tautR_line P) hu hU,firstR_res ((hv i).comp (baseR_cont P)) hu hU]
    apply sub_eq_zero.mpr
    exact (firstR_map hl hu (hd i).continuousOn hn).trans
      (firstR_span (hl.map hu (hd i).continuousOn hn) (((hv i).comp (baseR_cont P)).sub hU)
        hu fun p _ ↦ hs i hi _ _ p.property)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {d p: ℕ} {O: Set X} {U: Set Y} {A: Set Z} {f: Y → X} {g: Z → Y}
  {hf: Arrow U O f} {hg: Arrow A U g}
lemma isoH_bij (hf: Arrow U O f) (h: Bijective (act hf)): IsoH d hf:=by
  intro p _ y hy
  obtain ⟨x,hx,e⟩:=pureH.pre hf h.2 hy
  exact ⟨x,⟨hx,e⟩,fun z hz ↦ h.1 (hz.2.trans e.symm)⟩
lemma IsoH.congr (h: IsoH d hf) {f': Y → X} (k: Arrow U O f') (e: EqOn f f' U):
    IsoH d k:=by
  intro p hp y hy
  simpa only [← act_congr hf k e] using h hp hy
lemma IsoH.inj (h: IsoH d hf) (hp: p ≤ d) {x y: H O} (hx: pureH p x)
    (hy: pureH p y) (he: act hf x = act hf y): x = y:=
  (h hp (hy.act hf)).unique ⟨hx,he⟩ ⟨hy,rfl⟩
lemma IsoH.cancel (h: IsoH d (hf.comp hg)) (k: IsoH d hg): IsoH d hf:=by
  intro p hp y hy
  obtain ⟨x,⟨hx,he⟩,hu⟩:=h hp (hy.act hg)
  refine ⟨x,⟨hx,k.inj hp (hx.act hf) hy (by rw [act_comp,he])⟩,fun z hz ↦ hu z ⟨hz.1,?_⟩⟩
  rw [← act_comp hf hg,hz.2]
lemma isoH_cover [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
    {ι: Type} [Fintype ι] (h: Continuous f) (V: ι → Set X)
    (ho: ∀ i,IsOpen (V i)) (hs: univ ⊆ ⋃ i,V i)
    (k: ∀ i B (hb: IsOpen B),B ⊆ V i → IsoH d (Arrow.pre h hb)):
    IsoH d (Arrow.all h):=by
  apply isoH_of_hb
  refine hb_cover (h:=h) (fun _ ↦ pure_one _) V ho ?_ Finset.univ (by simpa using hs)
  intro i B hb hB
  simpa only [map_one] using (k i B hb hB).hb
lemma isoH_subtype (B: Set X) (ho: IsOpen O) (hi: O ⊆ B) {U: Set B}
    (hu: IsOpen U) (e: ∀ x: B,x ∈ U ↔ x.val ∈ O):
    IsoH d (show Arrow U O Subtype.val from
      ⟨hu,continuous_subtype_val.continuousOn,fun x hx ↦ (e x).mp hx⟩):=by
  classical
  apply isoH_bij
  by_cases h: B.Nonempty
  · let r: X → B:=fun x ↦ if hx: x ∈ B then ⟨x,hx⟩ else h.to_subtype.some
    have hr (x: X) (hx: x ∈ B): (r x).val = x:=by simp [r,hx]
    have hc: ContinuousOn r O:=by
      rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
      exact continuousOn_id.congr fun x hx ↦ hr x (hi hx)
    have hm: MapsTo r O U:=fun x hx ↦ (e _).mpr (by rwa [hr x (hi hx)])
    exact act_equiv _ ⟨ho,hc,hm⟩ (fun x _ ↦ Subtype.ext (hr _ x.property))
      (fun x hx ↦ hr _ (hi hx))
  · have ao:=eq_empty_of_forall_notMem fun x hx ↦ h ⟨_,hi hx⟩
    have au:=eq_empty_of_forall_notMem (s:=U) fun x _ ↦ h ⟨_,x.property⟩
    have zo (x: H O): x = 0:=by subst O; exact H_empty x
    have zu (x: H U): x = 0:=by subst U; exact H_empty x
    exact ⟨fun x y _ ↦ (zo x).trans (zo y).symm,fun y ↦ ⟨0,(map_zero _).trans (zu y).symm⟩⟩
def fstR (B: Set (X × Y)) (p: B):=p.val.1
lemma fstR_cont (B: Set (X × Y)): Continuous (fstR B):=
  continuous_subtype_val.fst
section
variable {V W: Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
structure ChartSet (B: Set (X × V)) (C: Set W) (O: Set X) where
  A: X → V →L[ℝ] W
  T: X → W →L[ℝ] V
  ca: ContinuousOn A O
  ct: ContinuousOn T O
  atw: ∀ x ∈ O,∀ w,A x (T x w) = w
  mem: ∀ x ∈ O,∀ v,(x,v) ∈ B ↔ A x v ∈ C
variable {B: Set (X × V)} {C: Set W}
lemma ChartSet.iso [TopologicalSpace.MetrizableSpace X] (m: ChartSet B C O) (hc: IsOpen C) {L: Set X}
    (hl: IsOpen L) (hi: L ⊆ O) (hs: IsoH d (firstH hl hc)):
    IsoH d (Arrow.pre (fstR_cont B) hl):=by
  let S:=B ∩ Prod.fst ⁻¹' L
  let a (x: X × V):=(x.1,m.A x.1 x.2)
  let t (x: X × W):=(x.1,m.T x.1 x.2)
  have hca: ContinuousOn a (Prod.fst ⁻¹' L):=
    continuous_fst.continuousOn.prodMk
      ((m.ca.comp continuous_fst.continuousOn fun _ h ↦ hi h).clm_apply continuous_snd.continuousOn)
  have he: S = Prod.fst ⁻¹' L ∩ a ⁻¹' (univ ×ˢ C):=by
    ext x
    change (x ∈ B ∧ x.1 ∈ L) ↔ x.1 ∈ L ∧ x.1 ∈ univ ∧ m.A x.1 x.2 ∈ C
    by_cases hx: x.1 ∈ L
    · simp [hx,m.mem _ (hi hx)]
    · simp [hx]
  have hop: IsOpen S:=he.symm ▸ hca.isOpen_inter_preimage
    (hl.preimage continuous_fst) (isOpen_univ.prod hc)
  have ha: Arrow S (L ×ˢ C) a:=
    ⟨hop,hca.mono inter_subset_right,fun x hx ↦ ⟨hx.2,(m.mem _ (hi hx.2) _).mp hx.1⟩⟩
  have ht: Arrow (L ×ˢ C) S t:=by
    refine ⟨hl.prod hc,continuous_fst.continuousOn.prodMk
      ((m.ct.comp continuous_fst.continuousOn fun _ h ↦ hi h.1).clm_apply
        continuous_snd.continuousOn),fun x hx ↦ ⟨(m.mem _ (hi hx.1) _).mpr ?_,hx.1⟩⟩
    rw [m.atw _ (hi hx.1)]
    exact hx.2
  let F (p: (X × V) × ℝ):=(p.1.1,(1-p.2) • (t (a p.1)).2 + p.2 • p.1.2)
  have hb: Bijective (act ha):=by
    refine act_retract ha ht (fun x hx ↦ Prod.ext rfl (m.atw _ (hi hx.1) _)) F ?_ ?_ ?_ ?_
    · have hi': MapsTo Prod.fst (S ×ˢ (univ: Set ℝ)) S:=fun _ h ↦ h.1
      have c:=(ht.cont.comp ha.cont ha.maps).comp continuous_fst.continuousOn hi'
      exact continuous_fst.fst.continuousOn.prodMk
        (((continuous_const.sub continuous_snd).continuousOn.smul c.snd).add
          (continuous_snd.smul continuous_fst.snd).continuousOn)
    · intro x hx r
      refine ⟨(m.mem _ (hi hx.2) _).mpr ?_,hx.2⟩
      change m.A x.1 ((1-r) • m.T x.1 (m.A x.1 x.2) + r • x.2) ∈ C
      rw [map_add,map_smul,map_smul,m.atw _ (hi hx.2),← add_smul,sub_add_cancel,one_smul]
      exact (ha.maps hx).2
    · intro x _
      simp [F,t,a]
    · intro x _
      simp [F]
  have hsub:=isoH_subtype (d:=d) B hop inter_subset_left (hl.preimage (fstR_cont B))
      (fun x ↦ (and_iff_right x.property).symm)
  exact (hs.comp (isoH_bij ha hb)).comp hsub
end
abbrev RSpace (n: ℕ):=EuclideanSpace ℝ (Fin n)
lemma rdim (n: ℕ): Module.finrank ℝ (RSpace n) = n:=by simp [RSpace]
section
variable [TopologicalSpace.MetrizableSpace X]
    {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
def restSet (P: X → V →L[ℝ] V): Set (X × V):={z | P z.1 z.2 ≠ 0}
lemma isoH_rest {P: X → V →L[ℝ] V} (hp: Continuous P)
    (he: ∀ x v,P x (P x v) = P x v) {r: ℕ} (hr: ∀ x,Module.finrank ℝ (P x).range = r)
    (hd: d+1 < r): IsoH d (Arrow.all (fstR_cont (restSet P))):=by
  obtain ⟨ι,_,L,hl,hm⟩:=charts_inj P hp he (fun x ↦ (hr x).trans (rdim r).symm)
  apply isoH_cover (fstR_cont _) L (fun i ↦ (hm i).1) hl
  intro i O ho hi
  obtain ⟨_,A,T,ha,ht,hat,hta⟩:=hm i
  have e (x: X) (hx: x ∈ L i) (v: V):
      (x,v) ∈ restSet P ↔ A x v ∈ punct (RSpace r):=by
    change P x v ≠ 0 ↔ A x v ≠ 0
    rw [← hta _ hx]
    exact not_congr ⟨fun h ↦ by rw [← hat _ hx (A x v),h,map_zero],fun h ↦ by rw [h,map_zero]⟩
  let c: ChartSet (restSet P) (punct (RSpace r)) (L i):=
    ⟨A,T,ha,ht.continuousOn,hat,e⟩
  exact c.iso (punct_open _) ho hi (prod_punct_iso ho (by rwa [rdim]))
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {d: ℕ} {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
lemma isoH_homeo (e: X ≃ₜ Y): IsoH d (Arrow.all e.continuous):=
  isoH_bij _ (act_equiv _ (Arrow.all e.symm.continuous)
    (fun x _ ↦ e.symm_apply_apply x) (fun x _ ↦ e.apply_symm_apply x))
def stief (W V: Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]: Set (W →L[ℝ] V):={T | Injective T}
lemma stiefOpen: IsOpen (stief W V):=ContinuousLinearMap.isOpen_injective
def residR (T: W →L[ℝ] V): V →L[ℝ] V:=ContinuousLinearMap.id ℝ V - T ∘L backR T
lemma residR_apply (T: W →L[ℝ] V) (v: V): residR T v = v - T (backR T v):=rfl
lemma residR_zero {T: W →L[ℝ] V} (h: Injective T) (w: W): residR T (T w) = 0:=by
  rw [residR_apply,backR_left h,sub_self]
lemma residR_idem {T: W →L[ℝ] V} (h: Injective T) (v: V):
    residR T (residR T v) = residR T v:=by
  rw [residR_apply T v]
  rw [map_sub,residR_zero h,sub_zero,residR_apply]
lemma residR_rank {T: W →L[ℝ] V} (h: Injective T):
    finrank ℝ (residR T).range = finrank ℝ V - finrank ℝ W:=by
  have he: (residR T).toLinearMap.ker = T.range:=by
    ext v
    change residR T v = 0 ↔ v ∈ T.range
    constructor
    · rw [residR_apply,sub_eq_zero]
      exact fun e ↦ ⟨_,e.symm⟩
    · rintro ⟨w,rfl⟩
      exact residR_zero h w
  have hr:=(residR T).toLinearMap.finrank_range_add_finrank_ker
  rw [he,show finrank ℝ T.range = finrank ℝ W from
    LinearMap.finrank_range_of_inj (f:=T.toLinearMap) h] at hr
  exact Nat.eq_sub_of_add_eq hr
def appendR (e: U ≃L[ℝ] W × ℝ) (T: W →L[ℝ] V) (v: V):=
  (T.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) ∘L e.toContinuousLinearMap
lemma appendR_apply (e: U ≃L[ℝ] W × ℝ) (T: W →L[ℝ] V) (v: V) (u: U):
    appendR e T v u = T (e u).1 + (e u).2 • v:=rfl
def dropR (e: U ≃L[ℝ] W × ℝ) (T: U →L[ℝ] V):=
  T ∘L e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ W ℝ
lemma dropR_apply (e: U ≃L[ℝ] W × ℝ) (T: U →L[ℝ] V) (w: W):
    dropR e T w = T (e.symm (w,0)):=rfl
lemma appendR_drop (e: U ≃L[ℝ] W × ℝ) (T: U →L[ℝ] V):
    appendR e (dropR e T) (T (e.symm (0,1))) = T:=by
  ext u
  rw [appendR_apply,dropR_apply,← map_smul,← map_smul,← map_add,← map_add]
  simp [Prod.smul_mk]
lemma appendR_ok (e: U ≃L[ℝ] W × ℝ) {T: W →L[ℝ] V} (h: Injective T) (v: V):
    Injective (appendR e T v) ↔ residR T v ≠ 0:=by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi hv
    have k:=hi (e.symm (-backR T v,1)) (by
      rw [appendR_apply,e.apply_symm_apply]
      rw [residR_apply,sub_eq_zero] at hv
      simp only [map_neg,one_smul,neg_add_eq_zero]
      exact hv.symm)
    have l:=congrArg (fun u ↦ (e u).2) k
    simp at l
  · intro hv u hu
    rw [appendR_apply] at hu
    have k:=congrArg (residR T) hu
    rw [map_add,residR_zero h,map_smul,zero_add,map_zero] at k
    have z:=(smul_eq_zero.mp k).resolve_right hv
    rw [z,zero_smul,add_zero] at hu
    exact e.injective (by rw [map_zero]; exact Prod.ext (h (hu.trans (map_zero T).symm)) z)
def remR (X: Type) (a: X × stief W V):=residR a.2.val
def peelR (X: Type) [TopologicalSpace X] (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e: U ≃L[ℝ] W × ℝ):
    restSet (remR (W:=W) (V:=V) X) ≃ₜ X × stief U V where
  toFun b:=(b.val.1.1,⟨appendR e b.val.1.2.val b.val.2,
    (appendR_ok e b.val.1.2.property _).mpr b.property⟩)
  invFun b:=
    have hi: Injective (dropR e b.2.val):=
      fun _ _ h ↦ congrArg Prod.fst (e.symm.injective (b.2.property h))
    ⟨((b.1,⟨_,hi⟩),b.2.val (e.symm (0,1))),
      (appendR_ok e hi _).mp (by rw [appendR_drop]; exact b.2.property)⟩
  left_inv:=by
    rintro ⟨⟨⟨x,⟨T,h⟩⟩,v⟩,hv⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) ?_)
    · change dropR e (appendR e T v) = T
      ext w
      simp [dropR_apply,appendR_apply]
    · change appendR e T v (e.symm (0,1)) = v
      simp [appendR_apply]
  right_inv b:=Prod.ext rfl (Subtype.ext (appendR_drop e b.2.val))
  continuous_toFun:=by
    apply Continuous.prodMk continuous_subtype_val.fst.fst
    apply Continuous.subtype_mk
    rw [continuous_clm_apply]
    intro u
    exact ((continuous_subtype_val.comp continuous_subtype_val.fst.snd).clm_apply
      continuous_const).add (continuous_const.smul continuous_subtype_val.snd)
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact (continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).clm_comp
      continuous_const).subtype_mk _)).prodMk
        ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)
variable [TopologicalSpace.MetrizableSpace X]
lemma isoH_stief_aux (X: Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (r: ℕ) (hw: finrank ℝ W = r) (hd: d+r < finrank ℝ V):
    IsoH d (Arrow.all (continuous_fst (X:=X) (Y:=stief W V))):=by
  induction r generalizing W with
  | zero =>
    have hs:=finrank_zero_iff.mp hw
    let z: stief W V:=⟨0,fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have eq (a: stief W V): a = z:=by
      apply Subtype.ext
      ext w
      rw [Subsingleton.elim w 0,map_zero,map_zero]
    exact isoH_bij _ (act_equiv _ (Arrow.all (continuous_id.prodMk (continuous_const (y:=z))))
      (fun x _ ↦ Prod.ext rfl (eq x.2).symm) (fun _ _ ↦ rfl))
  | succ r ih =>
    let e: W ≃L[ℝ] RSpace r × ℝ:=ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod,rdim,finrank_self,hw])
    have k:=ih (rdim r) (by omega)
    have ht: Continuous (fun a: X × stief (RSpace r) V ↦ a.2.val):=
      continuous_subtype_val.comp continuous_snd
    have hr: Continuous (remR (V:=V) (W:=RSpace r) X):=
      continuous_const.sub (ht.clm_comp (continuous_iff_continuousAt.mpr
        fun a ↦ (backR_cont a.2.property).comp (f:=fun a: X × stief (RSpace r) V ↦ a.2.val) (ht.continuousAt (x:=a))))
    have m:=isoH_rest (d:=d) hr (fun a ↦ residR_idem a.2.property)
      (fun a ↦ residR_rank a.2.property) (by rw [rdim]; omega)
    exact ((k.comp m).comp (isoH_homeo (peelR X V e).symm)).congr _ (fun _ _ ↦ rfl)
lemma isoH_openProd [TopologicalSpace.MetrizableSpace Y] {O: Set X} {U: Set Y} (ho: IsOpen O) (hu: IsOpen U)
    (h: IsoH d (Arrow.all (continuous_fst (X:=O) (Y:=U)))):
    IsoH d (firstH ho hu):=by
  have m:=isoH_subtype (d:=d) O ho (Subset.refl _) isOpen_univ
    (fun x ↦ iff_of_true trivial x.property)
  have k:=isoH_subtype (d:=d) (O ×ˢ U) (ho.prod hu) (Subset.refl _) isOpen_univ
    (fun x ↦ iff_of_true trivial x.property)
  let e: (O ×ˢ U: Set (X × Y)) ≃ₜ O × U:=
    { toFun:=fun x ↦ (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun:=fun x ↦ ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
      left_inv:=fun _ ↦ rfl
      right_inv:=fun _ ↦ rfl
      continuous_toFun:=(continuous_subtype_val.fst.subtype_mk _).prodMk
        (continuous_subtype_val.snd.subtype_mk _)
      continuous_invFun:=((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have r:=(m.comp h).comp (isoH_homeo e)
  apply IsoH.cancel (hf:=firstH ho hu) _ k
  exact r.congr _ (fun _ _ ↦ rfl)
lemma isoH_stief {O: Set X} (ho: IsOpen O) (hd: d + finrank ℝ W < finrank ℝ V):
    IsoH d (firstH ho (stiefOpen (W:=W) (V:=V))):=
  isoH_openProd ho stiefOpen (isoH_stief_aux O _ rfl hd)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {P: X → V →L[ℝ] V} {Q: Y → W →L[ℝ] W} {d r: ℕ}
structure Rbd (P: X → V →L[ℝ] V) (r: ℕ): Prop where
  cont: Continuous P
  idem: ∀ x v,P x (P x v) = P x v
  rk: ∀ x,finrank ℝ (P x).range = r
lemma Rbd.pull (h: Rbd P r) {f: Y → X} (hf: Continuous f): Rbd (P ∘ f) r:=
  ⟨h.cont.comp hf,fun x ↦ h.idem _,fun x ↦ h.rk _⟩
lemma Rbd.fix (h: Rbd P r) (x: X) (v: V): v ∈ (P x).range ↔ P x v = v:=by
  constructor
  · rintro ⟨w,rfl⟩
    exact h.idem x w
  · exact fun e ↦ ⟨v,e⟩
def MonoR (A: V →L[ℝ] V) (T: V →L[ℝ] W): Prop:=
  ∀ v,A v = v → T v = 0 → v = 0
def Place (W: Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P: X → V →L[ℝ] V): Set (X × (V →L[ℝ] W)):={z | MonoR (P z.1) z.2}
lemma Rbd.place [TopologicalSpace.MetrizableSpace X] (h: Rbd P r)
    (hd: d+r < finrank ℝ W): IsoH d (Arrow.all (fstR_cont (Place W P))):=by
  obtain ⟨ι,_,L,hl,hm⟩:=charts_inj P h.cont h.idem (fun x ↦ (h.rk x).trans (rdim r).symm)
  apply isoH_cover (fstR_cont _) L (fun i ↦ (hm i).1) hl
  intro i O ho hi
  obtain ⟨_,A,T,ha,ht,hat,hta⟩:=hm i
  have e (x: X) (hx: x ∈ L i) (z: V →L[ℝ] W):
      (x,z) ∈ Place W P ↔ z ∘L T x ∈ stief (RSpace r) W:=by
    change MonoR (P x) z ↔ Injective (z ∘L T x)
    rw [injective_iff_map_eq_zero]
    constructor
    · intro m w hw
      have he:=m (T x w) (by rw [← hta _ hx,hat _ hx]) hw
      rw [← hat _ hx w,he,map_zero]
    · intro m v hv hz
      have he:=m (A x v) (by rw [ContinuousLinearMap.comp_apply,hta _ hx,hv,hz])
      rw [← hv,← hta _ hx,he,map_zero]
  let c: ChartSet (Place W P) (stief (RSpace r) W) (L i):=
    ⟨fun x ↦ (ContinuousLinearMap.compL ℝ (RSpace r) V W).flip (T x),
      fun x ↦ (ContinuousLinearMap.compL ℝ V (RSpace r) W).flip (A x),
      (ContinuousLinearMap.continuous _ |>.comp ht).continuousOn,
      (ContinuousLinearMap.continuous _ |>.comp_continuousOn ha),
      fun x hx z ↦ by
        ext w
        change z (A x (T x w)) = z w
        rw [hat _ hx],e⟩
  exact c.iso stiefOpen ho hi (isoH_stief ho (by rwa [rdim]))
variable [CompleteSpace V] [CompleteSpace W]
def gramPair (A: V →L[ℝ] V) (T: V →L[ℝ] W):=
  ContinuousLinearMap.adjoint T ∘L T + ContinuousLinearMap.adjoint A ∘L A
lemma gramPair_cont {A: X → V →L[ℝ] V} {T: X → V →L[ℝ] W} (ha: Continuous A)
    (ht: Continuous T): Continuous (fun x ↦ gramPair (A x) (T x)):=
  ((ContinuousLinearMap.adjoint.continuous.comp ht).clm_comp ht).add
    ((ContinuousLinearMap.adjoint.continuous.comp ha).clm_comp ha)
lemma gramPair_inv {A: V →L[ℝ] V} {T: V →L[ℝ] W}
    (hi: ∀ v,A v = 0 → T v = 0 → v = 0):
    (gramPair A T).IsInvertible:=by
  let g:=gramPair A T
  have h: Injective g.toLinearMap:=by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have k:=congrArg (fun w ↦ inner ℝ w v) (show gramPair A T v = 0 from hv)
    simp only [gramPair,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      inner_add_left,ContinuousLinearMap.adjoint_inner_left,inner_zero_left] at k
    have a:=real_inner_self_nonneg (x:=T v)
    have b:=real_inner_self_nonneg (x:=A v)
    exact hi v ((inner_self_eq_zero (𝕜:=ℝ)).mp (by linarith)) ((inner_self_eq_zero (𝕜:=ℝ)).mp (by linarith))
  exact ⟨ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)),rfl⟩
def inverseR (A: V →L[ℝ] V) (T: V →L[ℝ] W):=
  A ∘L (gramPair (ContinuousLinearMap.id ℝ V - A) (T ∘L A)).inverse ∘L
    ContinuousLinearMap.adjoint (T ∘L A)
lemma MonoR.inv {A: V →L[ℝ] V} {T: V →L[ℝ] W} (h: MonoR A T):
    (gramPair (ContinuousLinearMap.id ℝ V - A) (T ∘L A)).IsInvertible:=by
  apply gramPair_inv
  intro v hv ht
  have he:=(sub_eq_zero.mp (show v - A v = 0 from hv)).symm
  apply h _ he
  exact (congrArg T he).symm.trans ht
lemma MonoR.left {A: V →L[ℝ] V} {T: V →L[ℝ] W} (h: MonoR A T)
    {v: V} (hv: A v = v): inverseR A T (T v) = v:=by
  let g:=gramPair (ContinuousLinearMap.id ℝ V - A) (T ∘L A)
  have e: g v = ContinuousLinearMap.adjoint (T ∘L A) (T v):=by
    have k: (ContinuousLinearMap.id ℝ V - A) v = 0:=sub_eq_zero.mpr hv.symm
    simp only [g,gramPair,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,k,
      map_zero,add_zero,hv]
  change A (g.inverse (ContinuousLinearMap.adjoint (T ∘L A) (T v))) = v
  rw [← e,show g.inverse (g v) = v from
    congrArg (fun f: V →L[ℝ] V ↦ f v) h.inv.inverse_comp_self,hv]
lemma Rbd.inv_cont {T: X → V →L[ℝ] W} (h: Rbd P r) (ht: Continuous T)
    (hi: ∀ x,MonoR (P x) (T x)): Continuous (fun x ↦ inverseR (P x) (T x)):=by
  have hc:=ht.clm_comp h.cont
  have hk:=gramPair_cont ((continuous_const (y:=ContinuousLinearMap.id ℝ V)).sub h.cont) hc
  apply h.cont.clm_comp
  refine Continuous.clm_comp ?_ (ContinuousLinearMap.adjoint.continuous.comp hc)
  exact continuous_iff_continuousAt.mpr fun x ↦ ((hi x).inv.contDiffAt_map_inverse
    (n:=0)).continuousAt.comp (f:=fun z ↦ gramPair (ContinuousLinearMap.id ℝ V - P z)
      (T z ∘L P z)) (hk.continuousAt (x:=x))
def moveR (P: X → V →L[ℝ] V) (T: X → V →L[ℝ] W) (x: X):=
  T x ∘L inverseR (P x) (T x)
lemma Rbd.move {T: X → V →L[ℝ] W} (h: Rbd P r) (ht: Continuous T)
    (hi: ∀ x,MonoR (P x) (T x)): Rbd (moveR P T) r:=by
  have he (x: X) (v: W): P x (inverseR (P x) (T x) v) = inverseR (P x) (T x) v:=
    h.idem x _
  refine ⟨ht.clm_comp (h.inv_cont ht hi),?_,?_⟩
  · intro x v
    exact congrArg (T x) ((hi x).left (he x v))
  · intro x
    let S:=(T x).toLinearMap.comp (P x).range.subtype
    have hs: Injective S:=by
      rw [injective_iff_map_eq_zero]
      exact fun v hv ↦ Subtype.ext (hi x _ ((h.fix x _).mp v.property) hv)
    have er: (moveR P T x).range = S.range:=by
      apply le_antisymm
      · rintro _ ⟨w,rfl⟩
        exact ⟨⟨_,(h.fix x _).mpr (he x w)⟩,rfl⟩
      · rintro _ ⟨v,rfl⟩
        exact ⟨T x v.val,congrArg (T x) ((hi x).left ((h.fix x _).mp v.property))⟩
    rw [er,LinearMap.finrank_range_of_inj hs,h.rk]
structure OverR (P: X → V →L[ℝ] V) (Q: Y → W →L[ℝ] W)
    (f: Y → X) (T: Y → W →L[ℝ] V): Prop where
  base: Continuous f
  cont: Continuous T
  mono: ∀ y,MonoR (Q y) (T y)
  mem: ∀ y w,Q y w = w → P (f y) (T y w) = T y w
variable {f: Y → X} {T: Y → W →L[ℝ] V}
lemma OverR.comp {Z: Type} [TopologicalSpace Z] {L: Z → U →L[ℝ] U}
    {g: Z → Y} {S: Z → U →L[ℝ] W} (h: OverR P Q f T) (k: OverR Q L g S):
    OverR P L (f ∘ g) (fun z ↦ T (g z) ∘L S z):=
  ⟨h.base.comp k.base,(h.cont.comp k.base).clm_comp k.cont,
    fun z v hv he ↦ k.mono z v hv (h.mono _ _ (k.mem z v hv) he),
    fun z v hv ↦ h.mem _ _ (k.mem z v hv)⟩
lemma OverR.range (h: OverR P Q f T) (hp: Rbd P r) (hq: Rbd Q r) (y: Y):
    (P (f y)).range = ((T y).toLinearMap.comp (Q y).range.subtype).range:=by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w,rfl⟩
    exact (hp.fix _ _).mpr (h.mem y _ ((hq.fix y _).mp w.property))
  · rw [hp.rk,← hq.rk y]
    apply LinearMap.finrank_range_of_inj
    rw [injective_iff_map_eq_zero]
    exact fun v hv ↦ Subtype.ext (h.mono y _ ((hq.fix y _).mp v.property) hv)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {P: X → V →L[ℝ] V} {Q: Y → U →L[ℝ] U} {d r: ℕ}
abbrev IdemR (V: Type) [NormedAddCommGroup V] [NormedSpace ℝ V]:=
  {p: V →L[ℝ] V // p ∘L p = p}
def Rbd.map (h: Rbd P r) (x: X): IdemR V:=
  ⟨P x,ContinuousLinearMap.ext (h.idem x)⟩
lemma Rbd.map_cont (h: Rbd P r): Continuous h.map:=h.cont.subtype_mk _
lemma Rbd.same {P': X → V →L[ℝ] V} (h: Rbd P r) (k: Rbd P' r)
    (he: ∀ x,(P x).range = (P' x).range) (z: H (univ: Set (IdemR V))):
    act (Arrow.all h.map_cont) z = act (Arrow.all k.map_cont) z:=by
  let L (x: X × ℝ):=(1-x.2) • P x.1 + x.2 • P' x.1
  have hl (x: X × ℝ): L x ∘L L x = L x:=by
    ext v
    have hm: L x v ∈ (P x.1).range:=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (show P x.1 v ∈ (P x.1).range from ⟨v,rfl⟩))
        (Submodule.smul_mem _ x.2 (by rw [he]; exact ⟨v,rfl⟩: P' x.1 v ∈ (P x.1).range))
    have hp:=(h.fix _ _).mp hm
    rw [he] at hm
    have hp':=(k.fix _ _).mp hm
    change (1-x.2) • P x.1 (L x v) + x.2 • P' x.1 (L x v) = L x v
    rw [hp,hp',← add_smul,sub_add_cancel,one_smul]
  apply act_hom _ _ (fun x ↦ ⟨L x,hl x⟩) _ (fun _ _ _ ↦ mem_univ _)
  · exact fun x _ ↦ Subtype.ext (by simp [L,Rbd.map])
  · exact fun x _ ↦ Subtype.ext (by simp [L,Rbd.map])
  · exact (((continuous_const.sub continuous_snd).smul (h.cont.comp continuous_fst)).add
      (continuous_snd.smul (k.cont.comp continuous_fst))).subtype_mk hl |>.continuousOn
structure Desc (W: Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (d r: ℕ) where
  dim: d+r < finrank ℝ W
  z: H (univ: Set (IdemR W))
  pure: pureH d z
variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]
def Rbd.push (W: Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W] (hp: Rbd P r):
    Rbd (moveR (P ∘ fstR (Place W P)) (fun z ↦ z.val.2)) r:=
  (hp.pull (fstR_cont _)).move continuous_subtype_val.snd fun z ↦ z.property
variable [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
lemma Desc.unique (c: Desc W d r) (hp: Rbd P r):
    ∃! x: H (univ: Set X),pureH d x ∧ act (Arrow.all (fstR_cont (Place W P))) x =
      act (Arrow.all (hp.push W).map_cont) c.z:=
  hp.place c.dim le_rfl (c.pure.act _)
def Desc.val (c: Desc W d r) (hp: Rbd P r):=(c.unique hp).exists.choose
lemma Desc.grade (c: Desc W d r) (hp: Rbd P r): pureH d (c.val hp):=
  (c.unique hp).exists.choose_spec.1
lemma Desc.eq (c: Desc W d r) (hp: Rbd P r):
    act (Arrow.all (fstR_cont (Place W P))) (c.val hp) =
      act (Arrow.all (hp.push W).map_cont) c.z:=
  (c.unique hp).exists.choose_spec.2
lemma Desc.along (c: Desc W d r) (hp: Rbd P r) {f: Y → X} (hf: Continuous f)
    {S: Y → V →L[ℝ] W} (hs: Continuous S) (hi: ∀ y,MonoR (P (f y)) (S y)):
    act (Arrow.all hf) (c.val hp) = act (Arrow.all ((hp.pull hf).move hs hi).map_cont) c.z:=by
  let m: Y → Place W P:=fun y ↦ ⟨(f y,S y),hi y⟩
  have hm: Continuous m:=(hf.prodMk hs).subtype_mk _
  have e:=congrArg (act (Arrow.all hm)) (c.eq hp)
  rw [act_comp,act_comp] at e
  exact e
lemma Desc.pull (c: Desc W d r) (hp: Rbd P r) {f: Y → X} (hf: Continuous f):
    act (Arrow.all hf) (c.val hp) = c.val (hp.pull hf):=by
  apply (c.unique (hp.pull hf)).unique _ (c.unique (hp.pull hf)).exists.choose_spec
  refine ⟨(c.grade hp).act _,?_⟩
  rw [act_comp]
  exact c.along hp (hf.comp (fstR_cont _)) continuous_subtype_val.snd fun z ↦ z.property
lemma Desc.nat (c: Desc W d r) (hp: Rbd P r) (hq: Rbd Q r)
    {f: Y → X} {T: Y → U →L[ℝ] V} (h: OverR P Q f T):
    act (Arrow.all h.base) (c.val hp) = c.val hq:=by
  let A:=Place W (P ∘ f)
  let g:=fstR A
  have hg: Continuous g:=fstR_cont _
  let S (z: A):=z.val.2
  have hs: Continuous S:=continuous_subtype_val.snd
  have hi (z: A): MonoR (P (f (g z))) (S z):=z.property
  let L (z: A):=S z ∘L T (g z)
  have hl: Continuous L:=hs.clm_comp (h.cont.comp hg)
  have hm (z: A): MonoR (Q (g z)) (L z):=
    fun v hv hz ↦ h.mono _ v hv (hi z _ (h.mem _ v hv) hz)
  apply ((hp.pull h.base).place c.dim).inj le_rfl ((c.grade hp).act _) (c.grade hq)
  rw [act_comp]
  refine (c.along hp (h.base.comp hg) hs hi).trans
    (Eq.trans ?_ (c.along hq hg hl hm).symm)
  apply Rbd.same
  intro z
  have ha:=hp.pull (h.base.comp hg)
  have hb:=hq.pull hg
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    let w:=inverseR (P (f (g z))) (S z) v
    have hw: w ∈ (P (f (g z))).range:=⟨_,rfl⟩
    rw [h.range hp hq] at hw
    obtain ⟨u,hu⟩:=hw
    have he: T (g z) u.val = w:=hu
    have eq: L z u.val = S z w:=congrArg (S z) he
    exact ⟨L z u.val,(congrArg (L z)
      ((hm z).left ((hq.fix _ _).mp u.property))).trans eq⟩
  · exact ((ha.move hs hi).rk z).trans ((hb.move hl hm).rk z).symm
variable {D: Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open scoped ComplexConjugate
open InnerProductSpace
variable {X: Type} [TopologicalSpace X] {O: Set X}
    {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {v: X → V} {w: X → W} {x: X} {a b: X → ℂ}
lemma Gauge.alter {f: X × X → ℂ} (ha: Gauge x f a)
    (hb: b x ≠ 0) (hc: ContinuousAt (fun y ↦ b y / a y) x):
    Gauge x f b:=by
  have hn:=div_ne_zero hb ha.1.self_of_nhds
  have hu: ∀ᶠ y in 𝓝 x,b y ≠ 0:=
    (hc.eventually_ne hn).mono fun y h e ↦ h (by simp [e])
  refine ⟨hu,?_⟩
  have ht:=ha.2.mul ((hc.comp (g:=fun y ↦ b y / a y) (f:=Prod.fst) (continuous_fst.continuousAt (x:=(x,x)))).tendsto.div
    (hc.comp (g:=fun y ↦ b y / a y) (f:=Prod.snd) (continuous_snd.continuousAt (x:=(x,x)))).tendsto hn)
  simp only [Pi.div_apply,comp_apply,div_self hn,mul_one] at ht
  apply ht.congr'
  filter_upwards [continuous_fst.continuousAt.eventually ha.1,
    continuous_snd.continuousAt.eventually ha.1] with y hy hz
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [show f y * a y.1 * (a y.2)⁻¹ * (b y.1 * (a y.1)⁻¹ * (a y.2 * (b y.2)⁻¹)) =
    f y * b y.1 * (b y.2)⁻¹ * (a y.1 * (a y.1)⁻¹) * (a y.2 * (a y.2)⁻¹) by ring,
    mul_inv_cancel₀ hy,mul_inv_cancel₀ hz,mul_one,mul_one]
lemma LineR.pair_zero (hv: LineR O v) (hw: LineR O w) (q: X → ℂ)
    (hn: ∀ x ∈ O,q x ≠ 0)
    (hq: ∀ x ∈ O,∀ a b,StepR x v a → StepR x w b →
      ContinuousAt (fun y ↦ q y / (a y * b y)) x):
    firstR O v + firstR O w = 0:=by
  rw [firstR,firstR,← curl_mul hv.flat hw.flat]
  apply curl_zero (v:=q)
  intro x hx
  obtain ⟨a,ha⟩:=hv x hx
  obtain ⟨b,hb⟩:=hw x hx
  exact (ha.gauge.mul hb.gauge).alter (hn _ hx) (hq _ hx _ _ ha hb)
def AntiR (J: V → W): Prop:=
  Continuous J ∧ ∀ z: ℂ,∀ u,J (z • u) = conj z • J u
variable {J: V → W}
lemma StepR.anti (h: StepR x v a) (hj: AntiR J) (hn: J (v x) ≠ 0):
    StepR x (J ∘ v) (fun y ↦ conj (a y)):=by
  refine ⟨hn,h.2.1.mono (fun y hy ↦ by simpa using hy),?_⟩
  simpa only [comp_def,hj.2,map_inv₀] using hj.1.continuousAt.comp h.2.2
lemma LineR.anti (h: LineR O v) (hj: AntiR J) (hn: ∀ x ∈ O,J (v x) ≠ 0):
    LineR O (J ∘ v):=by
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  exact ⟨_,ha.anti hj (hn _ hx)⟩
lemma firstR_anti (h: LineR O v) (hj: AntiR J) (hn: ∀ x ∈ O,J (v x) ≠ 0):
    firstR O (J ∘ v) = -firstR O v:=by
  apply eq_neg_of_add_eq_zero_right
  rw [firstR,firstR,← curl_mul h.flat (h.anti hj hn).flat]
  apply curl_zero (v:=fun x ↦ inner ℂ (v x) (v x))
  intro x hx
  obtain ⟨a,ha⟩:=h x hx
  refine (ha.gauge.mul (ha.anti hj (hn _ hx)).gauge).alter
    (inner_self_ne_zero.mpr ha.1) ?_
  apply (ha.2.2.inner (𝕜:=ℂ) ha.2.2).congr
  filter_upwards with y
  simp only [inner_smul_left,inner_smul_right,map_inv₀,Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
  ring
def QuadrR (B: V → ℂ): Prop:=Continuous B ∧ ∀ z: ℂ,∀ u,B (z • u) = z*z*B u
variable {B: V → ℂ}
lemma StepR.quad (h: StepR x v a) (hb: QuadrR B):
    ContinuousAt (fun y ↦ B (v y) / (a y*a y)) x:=by
  apply (hb.1.continuousAt.comp h.2.2).congr
  filter_upwards with y
  simp only [comp_apply,hb.2,div_eq_mul_inv,mul_inv_rev]
  ring
def driftR (v: X → V) (B: V → ℂ):={x | ‖B (v x)‖ < ‖v x‖ ^ 2}
variable [Nontrivial V] [FiniteDimensional ℂ V] [TopologicalSpace.MetrizableSpace X]
    {P: X → V →L[ℂ] V} {r: ℕ}
abbrev SplitR (P: X → V →L[ℂ] V) (B: V → ℂ):=↥(driftR (tautR P) B)
def nextR (P: X → V →L[ℂ] V) (B: V → ℂ): SplitR P B → X:=baseR P ∘ Subtype.val
lemma nextR_cont (P: X → V →L[ℂ] V) (B: V → ℂ): Continuous (nextR P B):=
  (baseR_cont P).comp continuous_subtype_val
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open scoped ComplexConjugate
open Module InnerProductSpace
variable {V Z: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z]
structure Twin (V Z: Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] where
  e: Z ≃ₗ[ℝ] V × V
  sm: ∀ (a: ℂ) (v: Z),e (a • v) =
    (a.re • (e v).1 - a.im • (e v).2,a.re • (e v).2 + a.im • (e v).1)
def twinStd (n: ℕ): Twin (E n) (CSpace n):=by
  let f: CSpace n →ₗ[ℝ] (E n × E n):=
    { toFun:=fun v ↦ (fun i ↦ (v i).re,fun i ↦ (v i).im)
      map_add':=by intros; ext <;> simp
      map_smul':=by intros; ext <;> simp }
  have hi: Injective f:=by
    intro x y h
    ext i
    exact Complex.ext (congrArg (fun w ↦ w.1 i) h) (congrArg (fun w ↦ w.2 i) h)
  have hd: finrank ℝ (CSpace n) = finrank ℝ (E n × E n):=by
    rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,bdim,finrank_prod]
    simp [E,two_mul]
  refine ⟨LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,?_⟩
  intro a v
  apply Prod.ext
  · funext i
    exact Complex.mul_re a (v i)
  · funext i
    exact Complex.mul_im a (v i)
def twinOf (V: Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]: Twin V (CSpace (finrank ℝ V)):=by
  let f:=(finBasis ℝ V).equivFun.symm
  let c:=twinStd (finrank ℝ V)
  refine ⟨c.e.trans (f.prodCongr f),?_⟩
  intro a v
  simp only [LinearEquiv.trans_apply,c.sm,LinearEquiv.prodCongr_apply,map_sub,map_add,map_smul]
namespace Twin
variable (c: Twin V Z)
def re: Z →L[ℝ] V:=
  ((LinearMap.fst ℝ V V).comp c.e.toLinearMap).toContinuousLinearMap
def cx (P: V →L[ℝ] V): Z →L[ℂ] Z:=
  LinearMap.toContinuousLinearMap (𝕜:=ℂ)
    { toFun:=fun v ↦ c.e.symm (P (c.e v).1,P (c.e v).2)
      map_add':=by intros; apply c.e.injective; simp
      map_smul':=by
        intro a v
        apply c.e.injective
        simp only [RingHom.id_apply,c.sm,LinearEquiv.apply_symm_apply,map_sub,map_add,map_smul] }
lemma parts (P: V →L[ℝ] V) (v: Z):
    c.e (c.cx P v) = (P (c.e v).1,P (c.e v).2):=c.e.apply_symm_apply _
lemma re_cx (P: V →L[ℝ] V) (v: Z): c.re (c.cx P v) = P (c.re v):=
  congrArg Prod.fst (c.parts P v)
lemma cx_rank (P: V →L[ℝ] V):
    finrank ℂ (c.cx P).range = finrank ℝ P.range:=by
  have he (v: Z) (hv: v ∈ (c.cx P).range):
      (c.e v).1 ∈ P.range ∧ (c.e v).2 ∈ P.range:=by
    obtain ⟨u,rfl⟩:=hv
    simp only [ContinuousLinearMap.coe_coe,c.parts]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  let T: (c.cx P).range →ₗ[ℝ] (P.range × P.range):=
    { toFun:=fun v ↦ (⟨_,(he v.val v.property).1⟩,⟨_,(he v.val v.property).2⟩)
      map_add':=by intros; apply Prod.ext <;> apply Subtype.ext <;> simp
      map_smul':=by intros; apply Prod.ext <;> apply Subtype.ext <;> simp }
  have ht: Bijective T:=by
    constructor
    · intro v w h
      exact Subtype.ext (c.e.injective (Prod.ext (congrArg (fun a ↦ a.1.val) h)
        (congrArg (fun a ↦ a.2.val) h)))
    · rintro ⟨⟨_,u,rfl⟩,⟨_,v,rfl⟩⟩
      refine ⟨⟨_,c.e.symm (u,v),rfl⟩,?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        simp only [T,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearMap.coe_coe,c.parts,LinearEquiv.apply_symm_apply]
  have hd:=(LinearEquiv.ofBijective T ht).finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_prod] at hd
  omega
variable {X: Type} [TopologicalSpace X] {P: X → V →L[ℝ] V} {r: ℕ}
lemma bd (hp: Rbd P r): Bdl (c.cx ∘ P) r:=by
  refine ⟨continuous_clm_apply.mpr fun v ↦ ?_,fun x v ↦ ?_,
    fun x ↦ (c.cx_rank (P x)).trans (hp.rk x)⟩
  · exact c.e.symm.toContinuousLinearEquiv.continuous.comp ((hp.cont.clm_apply (continuous_const (y:=(c.e v).1))).prodMk
      (hp.cont.clm_apply (continuous_const (y:=(c.e v).2))))
  · apply c.e.injective
    simp only [comp_apply,c.parts,hp.idem]
def J (v: Z): Z:=c.e.symm ((c.e v).1,-(c.e v).2)
lemma J_parts (v: Z): c.e (c.J v) = ((c.e v).1,-(c.e v).2):=c.e.apply_symm_apply _
lemma anti: AntiR c.J:=by
  refine ⟨c.e.symm.toContinuousLinearEquiv.continuous.comp (c.e.toContinuousLinearEquiv.continuous.fst.prodMk (c.e.toContinuousLinearEquiv.continuous.snd.neg)),?_⟩
  intro a v
  apply c.e.injective
  simp only [c.J_parts,c.sm,Complex.conj_re,Complex.conj_im,smul_neg,neg_smul,neg_neg]
  simp [add_comm,sub_eq_add_neg]
def B (v: Z):=inner ℂ (c.J v) v
lemma quad: QuadrR c.B:=by
  refine ⟨c.anti.1.inner (𝕜:=ℂ) continuous_id,?_⟩
  intro a v
  unfold B
  rw [c.anti.2,inner_smul_left,inner_smul_right,starRingEnd_self_apply,mul_assoc]
lemma mono {v: Z} (hv: ‖c.B v‖ < ‖v‖ ^ 2) {a: ℂ} (ha: c.re (a • v) = 0):
    a • v = 0:=by
  by_cases h: a = 0
  · rw [h,zero_smul]
  have he: c.J (a • v) = -(a • v):=by
    apply c.e.injective
    rw [c.J_parts,map_neg]
    apply Prod.ext
    · change c.re (a • v) = -c.re (a • v)
      rw [ha,neg_zero]
    · rfl
  have hn: ‖c.B (a • v)‖ = ‖a • v‖ ^ 2:=by
    rw [B,he,inner_neg_left,norm_neg,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [c.quad.2,norm_mul,norm_mul,norm_smul,mul_pow,← pow_two] at hn
  exact False.elim (hv.ne (mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) hn))
end Twin
variable {X: Type} [TopologicalSpace X] {P: X → V →L[ℝ] V} {r: ℕ}
    {A: X → Z →L[ℂ] Z}
local instance (priority:=low) realIp {U: Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U]: InnerProductSpace ℝ U:=InnerProductSpace.complexToReal
lemma Bdl.real (h: Bdl A r):
    Rbd (fun x ↦ (A x).restrictScalars ℝ) (2*r):=by
  refine ⟨continuous_clm_apply.mpr fun z ↦ h.cont.clm_apply continuous_const,h.idem,fun x ↦ ?_⟩
  change finrank ℝ (A x).range = _
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,h.rk]
lemma cp_bd: Bdl (fun p: CPt Z ↦ p.val) 1:=by
  refine ⟨continuous_subtype_val,fun p v ↦ ?_,fun p ↦ ?_⟩
  · rw [rep_apply p v,map_smul,rep_fix]
  have he: p.val.range = Submodule.span ℂ {rep p}:=by
    ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,(rep_apply p w).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z • rep p,show p.val (z • rep p) = _ by rw [map_smul,rep_fix]⟩
  rw [he,finrank_span_singleton (rep_ne p)]
def realPlane (p: CPt Z):=p.val.restrictScalars ℝ
lemma plane_bd: Rbd (realPlane (Z:=Z)) 2:=cp_bd.real
def rayPick (c: Twin V Z) (P: X → V →L[ℝ] V)
    (p: SplitR (c.cx ∘ P) c.B):=p.val.val.2
lemma Twin.pick [TopologicalSpace.MetrizableSpace X] [Nontrivial Z] (c: Twin V Z) (P: X → V →L[ℝ] V):
    OverR P (realPlane ∘ rayPick c P) (nextR (c.cx ∘ P) c.B) (fun _ ↦ c.re):=by
  refine ⟨nextR_cont _ _,continuous_const,?_,?_⟩
  · intro p v hv he
    have k: rat (rep (rayPick c P p)) v • rep (rayPick c P p) = v:=
      (rep_apply _ v).symm.trans hv
    rw [← k] at he ⊢
    exact c.mono p.property he
  · intro p v hv
    have k: rat (rep (rayPick c P p)) v • rep (rayPick c P p) = v:=
      (rep_apply _ v).symm.trans hv
    rw [← c.re_cx,← k,map_smul,show c.cx (P (nextR (c.cx ∘ P) c.B p))
      (rep (rayPick c P p)) = rep (rayPick c P p) from p.val.property]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {P: X → V →L[ℝ] V} {Q: X → W →L[ℝ] W} {r s m: ℕ}
lemma Rbd.difference {M: X → V →L[ℝ] V} (hp: Rbd P (r+s)) (hm: Rbd M r)
    (he: ∀ x v,P x (M x v) = M x v):
    Rbd (fun x ↦ P x - M x ∘L P x) s:=by
  let R x:=P x - M x ∘L P x
  have hr (x: X) (v: V): P x (R x v) = R x v:=by
    simp only [R,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub,hp.idem,he]
  have hz (x: X) (v: V): M x (R x v) = 0:=by
    simp only [R,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub,hm.idem,sub_self]
  refine ⟨hp.cont.sub (hm.cont.clm_comp hp.cont),?_,?_⟩
  · intro x v
    change P x (R x v) - M x (P x (R x v)) = R x v
    rw [hr,hz,sub_zero]
  intro x
  have hd: Disjoint (M x).range (R x).range:=by
    apply Submodule.disjoint_def.mpr
    rintro v hv ⟨w,rfl⟩
    exact ((hm.fix x _).mp hv).symm.trans (hz x w)
  have hl: (M x).range ⊔ (R x).range = (P x).range:=by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨w,rfl⟩
        exact (hp.fix _ _).mpr (he _ _)
      · rintro _ ⟨w,rfl⟩
        exact (hp.fix _ _).mpr (hr _ _)
    · rintro _ ⟨w,rfl⟩
      apply Submodule.mem_sup.mpr
      exact ⟨M x (P x w),⟨_,rfl⟩,R x w,⟨_,rfl⟩,add_sub_cancel _ _⟩
  have h:=Submodule.finrank_sup_add_finrank_inf_eq (M x).range (R x).range
  rw [hl,hd.eq_bot,finrank_bot,add_zero,hp.rk,hm.rk] at h
  exact (Nat.add_left_cancel h).symm
variable [CompleteSpace V] [CompleteSpace W]
variable {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z]
local instance (priority:=low) piecesIp {U: Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U]: InnerProductSpace ℝ U:=InnerProductSpace.complexToReal
structure ReadR (P: X → V →L[ℝ] V) (p: Fin m → X → CPt Z)
    (A: Fin m → X → V →L[ℝ] Z): Prop where
  line: ∀ i,Continuous (p i)
  cont: ∀ i,Continuous (A i)
  mem: ∀ i x v,(p i x).val (A i x v) = A i x v
  inj: ∀ x v,P x v = v → (∀ i,A i x v = 0) → v = 0
lemma ReadR.pull {p: Fin m → X → CPt Z} {A: Fin m → X → V →L[ℝ] Z}
    (h: ReadR P p A) {g: Y → X} (hg: Continuous g):
    ReadR (P ∘ g) (fun i ↦ p i ∘ g) (fun i ↦ A i ∘ g):=
  ⟨fun i ↦ (h.line i).comp hg,fun i ↦ (h.cont i).comp hg,
    fun i x ↦ h.mem i _,fun x ↦ h.inj _⟩
structure ReadOne (P: X → V →L[ℝ] V) (p: Fin m → X → CPt Z)
    (A: Fin m → X → V →L[ℝ] Z) (B: X → V →L[ℝ] ℝ): Prop where
  line: ∀ i,Continuous (p i)
  cont: ∀ i,Continuous (A i)
  extra: Continuous B
  mem: ∀ i x v,(p i x).val (A i x v) = A i x v
  inj: ∀ x v,P x v = v → (∀ i,A i x v = 0) → B x v = 0 → v = 0
lemma ReadOne.pull {p: Fin m → X → CPt Z} {A: Fin m → X → V →L[ℝ] Z}
    {B: X → V →L[ℝ] ℝ} (h: ReadOne P p A B) {g: Y → X} (hg: Continuous g):
    ReadOne (P ∘ g) (fun i ↦ p i ∘ g) (fun i ↦ A i ∘ g) (B ∘ g):=
  ⟨fun i ↦ (h.line i).comp hg,fun i ↦ (h.cont i).comp hg,h.extra.comp hg,
    fun i x ↦ h.mem i _,fun x ↦ h.inj _⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] {m d: ℕ}
    {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z]
local instance (priority:=low) tupleIp {B: Type} [NormedAddCommGroup B]
    [InnerProductSpace ℂ B]: InnerProductSpace ℝ B:=InnerProductSpace.complexToReal
abbrev Rays (Z: Type) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] (m: ℕ):=
  Fin m → CPt Z
variable (e: U ≃L[ℝ] (Fin m → Z) × ℝ)
def boxR (p: Rays Z m): U →L[ℝ] U:=
  e.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i ↦ realPlane (p i) ∘L ContinuousLinearMap.proj i).prodMap
      (ContinuousLinearMap.id ℝ ℝ) ∘L e.toContinuousLinearMap
lemma box_eq (p: Rays Z m) (v: U):
    e (boxR e p v) = (fun i ↦ realPlane (p i) ((e v).1 i),(e v).2):=
  e.apply_symm_apply _
lemma box_idem (p: Rays Z m) (v: U):
    boxR e p (boxR e p v) = boxR e p v:=by
  apply e.injective
  simp only [box_eq,plane_bd.idem]
lemma box_fix (p: Rays Z m) (v: U):
    boxR e p v = v ↔ ∀ i,realPlane (p i) ((e v).1 i) = (e v).1 i:=by
  rw [← e.injective.eq_iff,box_eq,Prod.mk.injEq]
  simp [funext_iff]
lemma box_bd: Rbd (boxR e) (2*m+1):=by
  refine ⟨continuous_clm_apply.mpr fun v ↦ ?_,box_idem e,fun p ↦ ?_⟩
  · change Continuous (fun p: Rays Z m ↦ e.symm (fun i ↦ realPlane (p i) ((e v).1 i),(e v).2))
    apply e.symm.continuous.comp
    exact (continuous_pi fun i ↦ ((plane_bd (Z:=Z)).cont.comp
      (continuous_apply (A:=fun _: Fin m ↦ CPt Z) i)).clm_apply
      (continuous_const (y:=(e v).1 i))).prodMk continuous_const
  let A:=((i: Fin m) → (realPlane (p i)).range) × ℝ
  let f: A →ₗ[ℝ] U:=
    { toFun:=fun v ↦ e.symm (fun i ↦ (v.1 i).val,v.2)
      map_add':=fun v w ↦ map_add e.symm (fun i ↦ (v.1 i).val,v.2) (fun i ↦ (w.1 i).val,w.2)
      map_smul':=fun a v ↦ map_smul e.symm a (fun i ↦ (v.1 i).val,v.2) }
  have hi: Injective f:=by
    intro a b h
    have h':=e.symm.injective h
    exact Prod.ext (funext fun i ↦ Subtype.ext (congrFun (congrArg Prod.fst h') i))
      (Prod.mk.inj h').2
  have he: (boxR e p).range = f.range:=by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨(fun i ↦ ⟨_,⟨(e w).1 i,rfl⟩⟩,(e w).2),rfl⟩
    rintro ⟨w,rfl⟩
    refine ⟨f w,(box_fix e p _).mpr fun i ↦ ?_⟩
    change realPlane _ ((e (e.symm _)).1 i) = (e (e.symm _)).1 i
    rw [e.apply_symm_apply]
    exact (plane_bd.fix _ _).mp (w.1 i).property
  rw [he,LinearMap.finrank_range_of_inj hi]
  unfold A
  rw [finrank_prod,finrank_self,finrank_pi_fintype]
  simp [plane_bd.rk,Nat.mul_comm]
def rayCoord (i: Fin m): U →L[ℝ] Z:=
  ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (Fin m → Z) ℝ ∘L e.toContinuousLinearMap
def realCoord: U →L[ℝ] ℝ:=
  ContinuousLinearMap.snd ℝ (Fin m → Z) ℝ ∘L e.toContinuousLinearMap
lemma box_read: ReadOne (boxR e) (fun i p ↦ p i)
    (fun i p ↦ realPlane (p i) ∘L rayCoord e i) (fun _ ↦ realCoord e):=by
  refine ⟨continuous_apply,fun i ↦ (plane_bd.cont.comp
    (continuous_apply i)).clm_comp continuous_const,continuous_const,
    fun i p v ↦ plane_bd.idem (p i) (rayCoord e i v),?_⟩
  intro p v h hv hb
  exact e.injective ((Prod.ext (funext fun i ↦ ((box_fix e p _).mp h i).symm.trans
    (hv i)) hb: e v = 0).trans (map_zero e).symm)
variable [CompleteSpace W] [CompleteSpace V] [CompleteSpace U] [TopologicalSpace.MetrizableSpace X]
    {P: X → V →L[ℝ] V} {A: Fin m → X → V →L[ℝ] Z} {B: X → V →L[ℝ] ℝ}
    {p: Fin m → X → CPt Z}
lemma ReadOne.map (h: ReadOne P p A B): Continuous (fun x i ↦ p i x):=
  continuous_pi h.line
lemma ReadOne.desc (h: ReadOne P p A B) (c: Desc W d (2*m+1)) (hp: Rbd P (2*m+1)):
    act (Arrow.all h.map) (c.val (box_bd e)) = c.val hp:=by
  let T (x: X):=e.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi (fun i ↦ A i x)).prod (B x)
  apply c.nat (box_bd e) hp (T:=T)
  refine ⟨h.map,continuous_clm_apply.mpr fun v ↦ ?_,?_,?_⟩
  · exact e.symm.continuous.comp ((continuous_pi fun i ↦
      (h.cont i).clm_apply continuous_const).prodMk (h.extra.clm_apply continuous_const))
  · intro x v hv he
    have eq:=e.symm.injective (he.trans (map_zero e.symm).symm)
    exact h.inj x v hv (fun i ↦ congrFun (congrArg Prod.fst eq) i) (congrArg Prod.snd eq)
  · intro x v _
    apply (box_fix e _ _).mpr
    have he: e (T x v) = (fun i ↦ A i x v,B x v):=e.apply_symm_apply _
    rw [he]
    exact fun i ↦ h.mem i x v
lemma ReadOne.perm (h: ReadOne P p A B) (σ: Equiv.Perm (Fin m)):
    ReadOne P (p ∘ σ) (A ∘ σ) B:=
  ⟨fun i ↦ h.line _,fun i ↦ h.cont _,h.extra,fun i ↦ h.mem _,
    fun x v hv ha ↦ h.inj x v hv fun i ↦ by simpa using ha (σ.symm i)⟩
lemma Desc.perm (c: Desc W d (2*m+1)) (σ: Equiv.Perm (Fin m)):
    act (Arrow.all (show Continuous (fun p: Rays Z m ↦ p ∘ σ)
      from continuous_pi fun i ↦ continuous_apply (σ i))) (c.val (box_bd e)) =
        c.val (box_bd e):=
  ((box_read e).perm σ).desc e c (box_bd e)
def Twin.jcl (t: Twin V Z): Z →L[ℝ] Z:=
  LinearMap.toContinuousLinearMap
    { toFun:=t.J
      map_add':=fun v w ↦ t.e.injective (by simp [t.J_parts,add_comm])
      map_smul':=fun a v ↦ t.e.injective (by simp [t.J_parts]) }
lemma Twin.jinj (t: Twin V Z): Injective t.jcl:=by
  apply LeftInverse.injective (g:=t.J)
  intro v
  apply t.e.injective
  change t.e (t.J (t.J v)) = t.e v
  simp [t.J_parts]
def Twin.flipR (t: Twin V Z) (u: CPt Z): CPt Z:=ray (t.J (rep u))
lemma Twin.jne (t: Twin V Z) (u: CPt Z): t.J (rep u) ≠ 0:=
  fun he ↦ rep_ne u (t.jinj (he.trans (map_zero t.jcl).symm))
lemma Twin.flip_cont (t: Twin V Z): Continuous t.flipR:=
  continuousOn_univ.mp ((rep_line.anti t.anti (fun u _ ↦ t.jne u)).ray isOpen_univ).cont
lemma Twin.flip_mem (t: Twin V Z) (u: CPt Z) (v: Z) (hv: u.val v = v):
    (t.flipR u).val (t.jcl v) = t.jcl v:=by
  have h: (t.flipR u).val (t.J (rep u)) = t.J (rep u):=by
    rw [flipR,ray_val (t.jne u)]
    rw [rproj_apply,rat_self (t.jne u),one_smul]
  rw [← hv,rep_apply u]
  change (t.flipR u).val (t.J (rat (rep u) v • rep u)) = t.J (rat (rep u) v • rep u)
  rw [t.anti.2,map_smul,h]
def Twin.turn (t: Twin V Z) (i: Fin m) (p: Rays Z m): Rays Z m:=
  fun j ↦ if j = i then t.flipR (p j) else p j
lemma Twin.turn_cont (t: Twin V Z) (i: Fin m): Continuous (t.turn i):=by
  apply continuous_pi
  intro j
  unfold turn
  by_cases h: j = i
  · simpa only [if_pos h,comp_def] using t.flip_cont.comp (continuous_apply (A:=fun _: Fin m ↦ CPt Z) j)
  · simpa only [if_neg h] using continuous_apply (A:=fun _: Fin m ↦ CPt Z) j
lemma Desc.turn (c: Desc W d (2*m+1)) (t: Twin V Z) (i: Fin m):
    act (Arrow.all (t.turn_cont i)) (c.val (box_bd e)) = c.val (box_bd e):=by
  let L (j: Fin m):=if j = i then t.jcl else ContinuousLinearMap.id ℝ Z
  let A (j: Fin m) (p: Rays Z m):=L j ∘L realPlane (p j) ∘L rayCoord e j
  have h: ReadOne (boxR e) (fun j p ↦ t.turn i p j) A (fun _ ↦ realCoord e):=by
    refine ⟨fun j ↦ (continuous_apply j).comp (t.turn_cont i),
      fun j ↦ continuous_const.clm_comp ((box_read e).cont j),
      continuous_const,fun j p v ↦ ?_,?_⟩
    · by_cases hj: j = i
      · simp only [A,L,Twin.turn,if_pos hj,ContinuousLinearMap.comp_apply]
        exact t.flip_mem _ _ ((box_read e).mem j p v)
      · simp only [A,L,Twin.turn,if_neg hj,ContinuousLinearMap.comp_apply]
        exact (box_read e).mem j p v
    · intro p v hv hz
      apply (box_read e).inj p v hv
      intro j
      have hj: Injective (L j):=by
        unfold L
        split
        · exact t.jinj
        · exact injective_id
      exact hj ((hz j).trans (map_zero (L j)).symm)
  exact h.desc e c (box_bd e)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] {m d n: ℕ}
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z]
def rayVar (i: Fin m): EH (Rays Z m):=
  eact (continuous_apply i) (rootR rep_line)
section Comm
variable {A B: Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
end Comm
variable {A: Type} [CommRing A] [Algebra ℝ A]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MO362233Top MO362233Small
variable {X: Type} [TopologicalSpace X] {a p m: ℕ}
lemma real_cls {c: Cochain X p} (hc: Cocycle c): δ c ∈ V univ:=
  fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hc s hs⟩
lemma pureH.cycle {x: H (univ: Set X)} (hx: pureH p x):
    ∃ c: Cochain X p,Cocycle c ∧ cls univ c = x:=by
  obtain ⟨c,hc,rfl⟩:=hx
  obtain ⟨b,hb,_,h⟩:=MO362233Germ.lift isClosed_univ (Cy_open.2 hc)
  exact ⟨b,hb,cls_eq h⟩
lemma real_exact {c: Cochain X (p+1)} (hc: Cocycle c):
    cls univ c = 0 ↔ ∃ b: Cochain X p,∀ s,Continuous s → c s = delta b s:=by
  rw [cls_zero_iff (real_cls hc)]
  constructor
  · intro h
    obtain ⟨b,hb⟩:=Ex_open.1 h
    let e:=c - δ b
    have he: Cocycle e:=fun s hs ↦ by
      change δ (c - δ b) s = 0
      rw [map_sub,δδ,sub_zero]
      exact hc s hs
    obtain ⟨b',-,hb'⟩:=small_acyclic
      (𝒰:={O | IsOpen O ∧ ∀ s,Continuous s → (∀ t,s t ∈ O) → e s = 0})
      (fun O hO ↦ hO.1) (fun x ↦ by
        obtain ⟨O,hO,hx,h3⟩:=hb x trivial
        exact ⟨O,⟨hO,h3⟩,hx⟩) he fun s hs ⟨O,hO,h3⟩ ↦ hO.2 s hs h3
    refine ⟨b+b',fun s hs ↦ ?_⟩
    have h4: delta b' s = c s - δ b s:=hb' s hs
    have h5: delta (b + b') s = δ b s + delta b' s:=congrFun (map_add δ b b') s
    rw [h5,h4,add_sub_cancel]
  rintro ⟨b,hb⟩
  exact Ex_open.2 ⟨b,fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ sub_eq_zero.mpr (hb s hs)⟩⟩
variable {I: Type} [Fintype I]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddeb059479a9d851a93e61fac0026524ba06192a/proofs/oeis-a234644.R1.H1.lean#L421-L456 (via LTS Wiki)
section
open Finset
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] {m n: ℕ}
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z]
lemma class_unit_ne (x: X): (1: H (univ: Set X)) ≠ 0:=by
  intro hz
  have h: (one: Cochain X 0) ∈ V univ:=
    (cls_zero_iff one_cy).mp hz
  obtain ⟨_,_,hx,he⟩:=h x trivial
  exact one_ne_zero (he (fun _ ↦ x) continuous_const fun _ ↦ hx: (1:ℝ) = 0)
lemma root_nil (hd: finrank ℂ Z = n): (rootR (rep_line (V:=Z)))^n = 0:=by
  apply incE_inj
  rw [map_pow,map_zero]
  have h:=congrArg (act (insert_unit (isOpen_univ (X:=CPt Z))))
    (hopf_power (X:=Unit) isOpen_univ hd)
  rw [map_pow,map_zero,act_curl (angleR_flat.act (secondH isOpen_univ isOpen_univ))] at h
  change curl univ angleR ^ n = _
  exact h
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module Metric
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z] {r n m: ℕ}
abbrev GeoR (P: X → Z →L[ℂ] Z):=
  {z: X × CPt Z // P z.1 ∘L z.2.val = z.2.val}
lemma projR_iff {L: Z →L[ℂ] Z} {p: CPt Z}:
    L ∘L p.val = p.val ↔ L (rep p) = rep p:=by
  constructor
  · intro e
    simpa only [ContinuousLinearMap.comp_apply,rep_fix] using
      DFunLike.congr_fun e (rep p)
  intro h
  ext z
  rw [ContinuousLinearMap.comp_apply,rep_apply,map_smul,h]
def geoHome (P: X → Z →L[ℂ] Z): GeoR P ≃ₜ ProjR P where
  toFun p:=⟨p.val,projR_iff.mp p.property⟩
  invFun p:=⟨p.val,projR_iff.mpr p.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=continuous_subtype_val.subtype_mk _
  continuous_invFun:=continuous_subtype_val.subtype_mk _
def lineR (P: X → Z →L[ℂ] Z) (p: GeoR P):=p.val.2
lemma lineR_cont (P: X → Z →L[ℂ] Z): Continuous (lineR P):=
  continuous_subtype_val.snd
variable {P: X → Z →L[ℂ] Z}
variable {l: List ℕ} {i: ℕ}
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {A: Type} [CommRing A] [Algebra ℝ A] {m d: ℕ}
def powsR (x: Fin m → A) (k: ℕ):=∑ i,x i ^ k
variable {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z] [CompleteSpace W] [CompleteSpace U]
def sysR (Z: Type) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    [Nontrivial Z] (m: ℕ):=powsR (fun i: Fin m ↦ rayVar (Z:=Z) i ^ 2)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Polynomial
section
variable {A B: Type} [CommRing A] [CommRing B] {p q: Polynomial A}
def remN (p: Polynomial A) (k: ℕ):=Polynomial.X^k * derivative p %ₘ p
def newt (p: Polynomial A) (k: ℕ):=(Polynomial.X * remN p k).coeff p.natDegree
lemma remN_prod [Nontrivial A] (hp: p.Monic) (hq: q.Monic) (k: ℕ):
    remN (p*q) k = remN p k * q + p * remN q k:=by
  have ht: (remN p k * q + p * remN q k).degree < (p*q).degree:=by
    rw [hq.degree_mul]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_mul_le _ _)
        (WithBot.add_lt_add_right (degree_ne_bot.mpr hq.ne_zero) (degree_modByMonic_lt _ hp))
    · exact lt_of_le_of_lt (degree_mul_le _ _)
        (WithBot.add_lt_add_left (degree_ne_bot.mpr hp.ne_zero) (degree_modByMonic_lt _ hq))
  conv => rhs; rw [← (modByMonic_eq_self_iff (hp.mul hq)).mpr ht]
  apply modByMonic_eq_of_dvd_sub (hp.mul hq)
  unfold remN
  rw [derivative_mul,modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div]
  refine ⟨(Polynomial.X^k * derivative p /ₘ p) + (Polynomial.X^k * derivative q /ₘ q),?_⟩
  ring
lemma remN_deg [Nontrivial A] (hp: p.Monic) (k: ℕ):
    (Polynomial.X * remN p k).natDegree ≤ p.natDegree:=by
  rw [natDegree_le_iff_degree_le,degree_le_iff_coeff_zero]
  intro m hm
  norm_cast at hm
  cases m with
  | zero => omega
  | succ m =>
    rw [coeff_X_mul]
    exact (degree_lt_iff_coeff_zero _ p.natDegree).mp
      (by rw [← degree_eq_natDegree hp.ne_zero]; exact degree_modByMonic_lt _ hp) _ (by omega)
lemma newt_mul (hp: p.Monic) (hq: q.Monic) (k: ℕ):
    newt (p*q) k = newt p k + newt q k:=by
  cases subsingleton_or_nontrivial A with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    rw [newt,remN_prod hp hq,hp.natDegree_mul hq,mul_add,← mul_assoc,
      mul_left_comm Polynomial.X p,coeff_add,coeff_mul_add_eq_of_natDegree_le (remN_deg hp k)
        le_rfl,coeff_mul_add_eq_of_natDegree_le le_rfl (remN_deg hq k),
      hp.coeff_natDegree,hq.coeff_natDegree,mul_one,one_mul]
    rfl
lemma newt_map (hp: p.Monic) (f: A →+* B) (k: ℕ):
    newt (p.map f) k = f (newt p k):=by
  cases subsingleton_or_nontrivial B with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    simp only [newt,remN,hp.natDegree_map,← coeff_map,Polynomial.map_mul,
      Polynomial.map_X,map_modByMonic f hp,Polynomial.map_pow,derivative_map]
lemma newt_line (x: A) (k: ℕ): newt (Polynomial.X-C x) k = x^k:=by
  cases subsingleton_or_nontrivial A with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    simp [newt,remN,modByMonic_X_sub_C_eq_C_eval,coeff_X_mul,← map_pow]
lemma newt_one (k: ℕ): newt (1: Polynomial A) k = 0:=by
  simpa using (newt_mul (monic_one (R:=A)) monic_one k)
lemma newt_roots (l: List A) (k: ℕ):
    newt (linProd l) k = (l.map fun x ↦ x^k).sum:=by
  induction l with
  | nil => exact newt_one k
  | cons x l h =>
    rw [linProd_cons,newt_mul (monic_X_sub_C _) (linProd_monic _),h,newt_line]
    simp
lemma newt_X_pow (n k: ℕ) (hk: 0 < k):
    newt (Polynomial.X^n: Polynomial A) k = 0:=by
  induction n with
  | zero => rw [pow_zero,newt_one]
  | succ n ih =>
    rw [pow_succ,newt_mul (monic_X_pow _) monic_X,ih,zero_add]
    simpa [zero_pow hk.ne'] using newt_line (0:A) k
end
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
variable {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
variable {P: X → V →L[ℂ] V} {Q: Y → W →L[ℂ] W} {r: ℕ}
lemma Bdl.charR_lt (h: Bdl P (r+1)):
    (∑ i: Fin (r+1),C (h.coefs i) * Polynomial.X ^ i.val).degree < ↑(r+1):=by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C_mul_X_pow,if_neg (by omega)]
lemma Bdl.monic (h: Bdl P (r+1)): h.charR.Monic:=monic_X_pow_sub h.charR_lt
lemma Bdl.degree [Nontrivial (EH X)] (h: Bdl P (r+1)):
    h.charR.natDegree = r+1:=by
  have he:=h.charR_lt
  rw [← degree_X_pow (R:=EH X)] at he
  exact natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt he).trans
    (degree_X_pow _))
def Bdl.s (h: Bdl P (r+1)):=newt h.charR
lemma Bdl.s_pull (h: Bdl P (r+1)) {f: Y → X} (hf: Continuous f) (k: ℕ):
    (h.pull hf).s k = eact hf (h.s k):=by
  rw [s,← h.charR_pull hf,newt_map h.monic]
  rfl
variable {R: X → W →L[ℂ] W} {n: ℕ}
def Bdl.substR (h: Bdl P (r+1)) (R: X → W →L[ℂ] W):=
  h.charR.eval₂ (epR R).toRingHom (exi R)
lemma Bdl.subst_eq (h: Bdl P (r+1)) (R: X → W →L[ℂ] W):
    h.substR R = exi R ^ (r+1) - ∑ i: Fin (r+1),epR R (h.coefs i) * exi R ^ i.val:=by
  simp only [substR,charR,eval₂_sub,eval₂_pow,eval₂_X,eval₂_finsetSum,eval₂_mul,eval₂_C]
  rfl
lemma Bdl.subst_pure (h: Bdl P (r+1)) (R: X → W →L[ℂ] W):
    pureH (2*(r+1)) (incE _ (h.substR R)):=by
  simp only [h.subst_eq,map_sub,map_pow,map_sum,map_mul,incE_pr,incE_xi]
  exact ((xiR_pure R).pow _).sub (pure_sum fun i ↦
    ((h.coefs_pure i).act _).mul ((xiR_pure R).pow _) (by omega))
lemma Bdl.subst_self (h: Bdl P (r+1)): h.substR P = 0:=by
  rw [h.subst_eq]
  exact sub_eq_zero.mpr h.rel.symm
lemma Bdl.subst_zero (h: Bdl P (r+1)) {O: Set (ProjR R)} (ho: IsOpen O)
    {T: X → W →L[ℂ] V} (ht: Continuous T)
    (he: ∀ p ∈ O,T (baseR R p) (tautR R p) ≠ 0)
    (hm: ∀ x v,R x v = v → P x (T x v) = T x v):
    res ho (subset_univ _) (incE _ (h.substR R)) = 0:=by
  let f (p: ProjR R):=T (baseR R p) (tautR R p)
  have hl:=((tautR_line R).sub (subset_univ O)).nonzero ho
    (ht.comp (baseR_cont R)).continuousOn he
  classical
  rcases O.eq_empty_or_nonempty with heO|⟨a,ha⟩
  · subst O; exact H_empty _
  let z: ProjR R → ProjR P:=fun p ↦ if hp: p ∈ O then
      ⟨(baseR R p,ray (f p)),rep_ray_fix (he _ hp) (hm _ _ p.property)⟩ else
      ⟨(baseR R a,ray (f a)),rep_ray_fix (he _ ha) (hm _ _ a.property)⟩
  have hz: Arrow O univ z:=by
    refine ⟨ho,?_,mapsTo_univ _ _⟩
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact ((baseR_cont R).continuousOn.prodMk hl.1.cont).congr fun p hp ↦ by simp [z,hp,f]
  have hi: res ho (subset_univ _) (xiR R) = act hz (xiR P):=by
    rw [xiR,firstR_res (tautR_line R) ho,xiR,firstR_pull (tautR_line P) hz,hl.2]
    rw [← firstR_pull rep_line hl.1]
    change _ = firstR O (rep ∘ fun p ↦ (z p).val.2)
    rw [← firstR_pull rep_line
      (show Arrow O univ (fun p ↦ (z p).val.2) from
        ⟨ho,(continuous_subtype_val.comp_continuousOn hz.cont).snd,mapsTo_univ _ _⟩)]
    apply act_congr
    intro p hp
    simp [z,hp,f]
  have ha (x): res ho (subset_univ _) (act (Arrow.all (baseR_cont R)) x) =
      act hz (act (Arrow.all (baseR_cont P)) x):=by
    rw [res,act_comp,act_comp]
    apply act_congr
    intro p hp
    simp [z,hp,baseR]
  have hh:=congrArg (fun x ↦ act hz (incE _ x)) h.subst_self
  simp only [subst_eq,map_zero,map_sub,map_pow,map_sum,map_mul,incE_pr,incE_xi,ha,hi] at hh ⊢
  exact hh
variable {U: Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [Nontrivial U]
    {F: X → U →L[ℂ] U} {a: ℕ}
lemma Bdl.whitney (h: Bdl P (r+1)) (g: Bdl R (n+1)) (l: Bdl F (a+1))
    (ha: a+1 = r+1+(n+1)) {T: X → U →L[ℂ] V} {S: X → U →L[ℂ] W}
    (ht: Continuous T) (hs: Continuous S)
    (hm: ∀ x v,F x v = v → P x (T x v) = T x v)
    (hn: ∀ x v,F x v = v → R x (S x v) = S x v)
    (hi: ∀ x v,F x v = v → T x v = 0 → S x v = 0 → v = 0):
    l.charR = h.charR * g.charR:=by
  cases subsingleton_or_nontrivial (EH X) with
  | inl hz => exact Subsingleton.elim _ _
  | inr hz =>
    apply l.charR_eq (h.monic.mul g.monic) (by rw [h.monic.natDegree_mul g.monic,
      h.degree,g.degree,ha])
    rw [eval₂_mul]
    apply incE_inj
    rw [map_mul,map_zero]
    have ho:=(tautR_line F).open_map isOpen_univ (ht.comp (baseR_cont F)).continuousOn
    have hw:=(tautR_line F).open_map isOpen_univ (hs.comp (baseR_cont F)).continuousOn
    refine cover_mul (h.subst_pure F) (g.subst_pure F) ho hw (subset_univ _) (subset_univ _)
      ?_ (h.subst_zero ho ht (fun _ hp ↦ hp.2) hm) (g.subst_zero hw hs (fun _ hp ↦ hp.2) hn)
    intro p hp
    by_cases e: T (baseR F p) (tautR F p) = 0
    · exact Or.inr ⟨hp,fun h0 ↦ rep_ne _ (hi _ _ p.property e h0)⟩
    exact Or.inl ⟨hp,e⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    {V W U: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {Z C: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [FiniteDimensional ℂ C]
    {P: X → V →L[ℝ] V} {Q: Y → W →L[ℝ] W} {r s n k: ℕ}
namespace Twin
lemma fixed (u: Twin W C) {L: W →L[ℝ] W} {v: C} (hv: u.cx L v = v):
    L (u.e v).1 = (u.e v).1 ∧ L (u.e v).2 = (u.e v).2:=by
  have h:=u.parts L v
  rw [hv] at h
  exact ⟨congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩
def extendC (t: Twin W C) (A: W →L[ℝ] Z): C →L[ℂ] Z:=
  LinearMap.toContinuousLinearMap (𝕜:=ℂ)
    { toFun:=fun v ↦ A (t.e v).1 + Complex.I • A (t.e v).2
      map_add':=by intros; simp only [map_add,Prod.fst_add,Prod.snd_add,smul_add]; abel
      map_smul':=by
        intro a v
        simp only [t.sm,map_sub,map_add,map_smul,RingHom.id_apply,smul_add,
          ← Complex.coe_smul,smul_smul]
        rw [← Complex.re_add_im a]
        simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,zero_mul,mul_one,mul_zero,
          sub_zero,add_zero,zero_add,add_smul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_smul]
        rw [mul_comm Complex.I,mul_comm Complex.I,add_mul,mul_assoc _ Complex.I,
          Complex.I_mul_I,mul_neg_one,add_smul,neg_smul]
        abel }
lemma extendC_eval (t: Twin W C) (A: W →L[ℝ] Z) (v: C):
    t.extendC A v = A (t.e v).1 + Complex.I • A (t.e v).2:=rfl
lemma extendC_cont (t: Twin W C) {A: Y → W →L[ℝ] Z} (h: Continuous A):
    Continuous (t.extendC ∘ A):=by
  apply continuous_clm_apply.mpr
  intro v
  exact (h.clm_apply (continuous_const (y:=(t.e v).1))).add
    (continuous_const.smul (h.clm_apply (continuous_const (y:=(t.e v).2))))
end Twin
local instance (priority:=low) pnPos (A: Type) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [Nontrivial A]:
    NeZero (finrank ℝ A):=⟨finrank_pos.ne'⟩
variable [Nontrivial V] [Nontrivial W] [Nontrivial U]
def Rbd.pn (hp: Rbd P (r+1)) (k: ℕ): EH X:=
  (2⁻¹: ℝ) • ((twinOf V).bd hp).s (2*k)
variable [Nontrivial Z] [Nontrivial C]
lemma Bdl.s_lines {F: X → C →L[ℂ] C} (h: Bdl F (r+1)) {ι: Type} [Fintype ι]
    (hl: Fintype.card ι = r+1) {v: ι → X → Z} (hv: ∀ i,LineR univ (v i))
    {T: ι → X → C →L[ℂ] Z} (ht: ∀ i,Continuous (T i))
    (hs: ∀ i x z,F x z = z → ∃ a: ℂ,T i x z = a • v i x)
    (hi: ∀ x z,F x z = z → (∀ i,T i x z = 0) → z = 0) (k: ℕ):
    h.s k = ∑ i,rootR (hv i) ^ k:=by
  let e:=(Fintype.equivFin ι).symm
  have he:=h.charR_lines (List.ofFn e) (by simpa using hl) hv ht
    (fun i _ ↦ hs i) fun x z hz hn ↦ by
      by_contra! h
      exact hn (hi _ _ hz fun i ↦ h i (List.mem_ofFn.mpr (e.surjective i)))
  rw [Bdl.s,he,newt_roots,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  exact e.sum_comp (fun i ↦ rootR (hv i) ^ k)
lemma line_const {z: Z} (hz: z ≠ 0): LineR (univ: Set X) (fun _ ↦ z):=
  fun _ _ ↦ ⟨fun _ ↦ 1,hz,Eventually.of_forall (fun _ ↦ one_ne_zero),continuousAt_const⟩
lemma root_const {z: Z} (hz: z ≠ 0): rootR (line_const (X:=X) hz) = 0:=by
  apply incE_inj
  rw [map_zero]
  exact firstR_cont continuousOn_const isOpen_univ fun _ _ ↦ hz
lemma Bdl.s_const {L: Z →L[ℂ] Z} (h: Bdl (fun _: X ↦ L) (r+1)) (hk: 0 < k):
    h.s k = 0:=by
  cases isEmpty_or_nonempty X with
  | inl he =>
    apply incE_inj
    rw [map_zero]
    exact (show ∀ a: H (univ: Set X),a = 0 by rw [show (univ: Set X) = ∅ by ext x; exact isEmptyElim x]; exact H_empty) _
  | inr he =>
    let e:=(finBasisOfFinrankEq ℂ L.range (h.rk he.some)).equivFun
    let T (i: Fin (r+1)):=((LinearMap.proj i).comp
      (e.toLinearMap.comp L.toLinearMap.rangeRestrict)).toContinuousLinearMap
    have hi (x: X) (v: Z) (hv: L v = v) (hz: ∀ i,T i v = 0): v = 0:=by
      have he: L.toLinearMap.rangeRestrict v = 0:=
        e.injective ((funext hz: e _ = 0).trans (map_zero e).symm)
      exact hv.symm.trans (congrArg Subtype.val he)
    rw [h.s_lines (Fintype.card_fin (r+1)) (fun _ ↦ line_const (z:=(1:ℂ)) one_ne_zero)
      (T:=fun i _ ↦ T i) (fun _ ↦ continuous_const)
      (fun i x v _ ↦ ⟨_,(mul_one _).symm⟩) hi]
    apply Finset.sum_eq_zero
    intro i _
    exact (congrArg (fun a: EH X ↦ a ^ k) (root_const (z:=(1:ℂ)) one_ne_zero)).trans
      (zero_pow hk.ne')
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Z: Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z] {m n k d: ℕ}
local instance (priority:=low) idPos (A: Type) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [Nontrivial A]:
    NeZero (finrank ℝ A):=⟨finrank_pos.ne'⟩
lemma Twin.pair_zero (t: Twin W Z) (a b: Z)
    (h: a + Complex.I • b = 0) (g: t.jcl a + Complex.I • t.jcl b = 0):
    a = 0 ∧ b = 0:=by
  have u:=congrArg t.jcl h
  rw [map_add,map_zero,show t.jcl (Complex.I • b) = -Complex.I • t.jcl b by
    rw [← Complex.conj_I]; exact t.anti.2 _ _,neg_smul] at u
  have v: (2:ℂ) • t.jcl a = 0:=by rw [two_smul]; linear_combination (norm:=abel) g + u
  have ha:=t.jinj (((smul_eq_zero.mp v).resolve_left (by norm_num)).trans
    (map_zero t.jcl).symm)
  rw [ha,zero_add] at h
  exact ⟨ha,(smul_eq_zero.mp h).resolve_left Complex.I_ne_zero⟩
variable [Nontrivial V] {P: X → V →L[ℝ] V}
lemma rootR_neg (t: Twin W Z) {v: X → Z} (h: LineR univ v)
    (hn: ∀ x ∈ (univ: Set X),t.J (v x) ≠ 0):
    rootR (h.anti t.anti hn) = -rootR h:=by
  apply incE_inj
  rw [map_neg]
  exact firstR_anti h t.anti hn
set_option maxHeartbeats 500000 in
lemma Rbd.pn_lines (hp: Rbd P (n+1)) (t: Twin W Z)
    {ι κ: Type} [Fintype ι] [Fintype κ] (hd: Fintype.card ι * 2 + Fintype.card κ = n+1)
    {v: ι → X → Z} (hv: ∀ i,LineR univ (v i))
    {A: ι → X → V →L[ℝ] Z} (ha: ∀ i,Continuous (A i))
    {B: κ → X → V →L[ℝ] ℝ} (hb: ∀ j,Continuous (B j))
    (hm: ∀ i x w,P x w = w → ∃ a: ℂ,A i x w = a • v i x)
    (hi: ∀ x w,P x w = w → (∀ i,A i x w = 0) → (∀ j,B j x w = 0) → w = 0)
    (hk: 0 < k): hp.pn k = ∑ i,(rootR (hv i) ^ 2) ^ k:=by
  obtain ⟨z,hz⟩:=exists_ne (0:Z)
  let u:=twinOf V
  let F: (ι × Bool) ⊕ κ → X → Z:=Sum.elim
    (fun i ↦ if i.2 then v i.1 else t.J ∘ v i.1) (fun _ _ ↦ z)
  have jn i: ∀ x ∈ (univ: Set X),t.J (v i x) ≠ 0:=fun x hx h ↦
    (hv i).ne hx (t.jinj (h.trans (map_zero t.jcl).symm))
  have hf (i): LineR univ (F i):=by
    rcases i with ⟨i,_|_⟩ | j
    · exact (hv i).anti t.anti (jn i)
    · exact hv i
    exact line_const hz
  let R: (ι × Bool) ⊕ κ → X → V →L[ℝ] Z:=Sum.elim
    (fun i x ↦ if i.2 then A i.1 x else t.jcl ∘L A i.1 x)
    (fun j x ↦ (B j x).smulRight z)
  have hr (i): Continuous (R i):=by
    rcases i with ⟨i,_|_⟩ | j
    · exact continuous_const.clm_comp (ha i)
    · exact ha i
    exact continuous_clm_apply.mpr fun a ↦ ((hb j).clm_apply continuous_const).smul continuous_const
  have hl: Fintype.card ((ι × Bool) ⊕ κ) = n+1:=by simpa using hd
  have hs (i) (x: X) (a) (h: (u.cx ∘ P) x a = a):
      ∃ b: ℂ,(u.extendC ∘ R i) x a = b • F i x:=by
    change ∃ b: ℂ,u.extendC (R i x) a = b • _
    rw [u.extendC_eval]
    have h' (w) (hw: P x w = w): ∃ b: ℂ,R i x w = b • F i x:=by
      rcases i with ⟨i,_|_⟩ | j
      · obtain ⟨r,hr⟩:=hm i x w hw
        refine ⟨(starRingEnd ℂ) r,?_⟩
        change t.J (A i x w) = _ • t.J (v i x)
        rw [hr,t.anti.2]
      · exact hm _ _ _ hw
      exact ⟨↑(B j x w),(Complex.coe_smul _ _).symm⟩
    obtain ⟨b,hb'⟩:=h' _ (u.fixed h).1
    obtain ⟨c,hc'⟩:=h' _ (u.fixed h).2
    exact ⟨b+Complex.I*c,by rw [hb',hc',smul_smul,add_smul]⟩
  have hu (x: X) (a) (h: (u.cx ∘ P) x a = a)
      (e: ∀ i,(u.extendC ∘ R i) x a = 0): a = 0:=by
    have h1 i:=t.pair_zero _ _ (show A i x (u.e a).1 + Complex.I • A i x (u.e a).2 = 0
      from e (.inl (i,true))) (e (.inl (i,false)))
    have h2 j: B j x (u.e a).1 = 0 ∧ B j x (u.e a).2 = 0:=by
      have g: B j x (u.e a).1 • z + Complex.I • B j x (u.e a).2 • z = 0:=e (.inr j)
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul] at g
      have q:=(smul_eq_zero.mp g).resolve_right hz
      exact ⟨by simpa using congrArg Complex.re q,by simpa using congrArg Complex.im q⟩
    exact u.e.injective ((Prod.ext (hi _ _ (u.fixed h).1 (fun i ↦ (h1 i).1) fun j ↦ (h2 j).1)
      (hi _ _ (u.fixed h).2 (fun i ↦ (h1 i).2) fun j ↦ (h2 j).2):
        u.e a = 0).trans (map_zero u.e).symm)
  rw [pn,(u.bd hp).s_lines hl hf (fun i ↦ u.extendC_cont (hr i)) hs hu,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h0 j: rootR (hf (.inr j)) = 0:=root_const hz
  simp only [h0,zero_pow (show 2*k ≠ 0 by omega),Finset.sum_const_zero,add_zero,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg: rootR (hf (.inl (i,false))) = -rootR (hv i):=by
    change rootR ((hv i).anti t.anti (jn i)) = _
    exact rootR_neg t (hv i) (jn i)
  rw [Fintype.sum_bool,hneg,show rootR (hf (.inl (i,true))) = rootR (hv i) from rfl,
    pow_mul,pow_mul,neg_sq,← two_smul ℝ,smul_inv_smul₀ (by norm_num)]
lemma ReadOne.pn {p: Fin m → X → CPt Z} {A: Fin m → X → V →L[ℝ] Z} {B: X → V →L[ℝ] ℝ}
    (h: ReadOne P p A B) (t: Twin W Z) (hp: Rbd P (2*m+1)) (hk: 0 < k):
    hp.pn k = eact h.map (sysR Z m k):=by
  rw [hp.pn_lines t (κ:=Unit) (by simp [mul_comm])
    (fun i ↦ rep_line.comp (h.line i)) h.cont (B:=fun _ ↦ B) (fun _ ↦ h.extra)
    (fun i x w _ ↦ ⟨_,(h.mem i x w).symm.trans (rep_apply _ _)⟩)
    (fun x w hw ha hb ↦ h.inj x w hw ha (hb ())) hk,sysR,powsR,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow,map_pow,rayVar,eact_comp,rootR_act]
variable {L M: Type} [CommRing L] [Algebra ℝ L] [CommRing M] [Algebra ℝ M]
variable [CompleteSpace V] [CompleteSpace W] {U: Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {m r s: ℕ} {P: X → V →L[ℂ] V}
lemma Bdl.difference {M: X → V →L[ℂ] V} (hp: Bdl P (r+s)) (hm: Bdl M r)
    (he: ∀ x v,P x (M x v) = M x v):
    Bdl (fun x ↦ P x - M x ∘L P x) s:=by
  let R x:=P x - M x ∘L P x
  have hr (x: X) (v: V): P x (R x v) = R x v:=by
    simp only [R,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub,hp.idem,he]
  have hz (x: X) (v: V): M x (R x v) = 0:=by
    simp only [R,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub,hm.idem,sub_self]
  refine ⟨hp.cont.sub (hm.cont.clm_comp hp.cont),?_,?_⟩
  · intro x v
    change P x (R x v) - M x (P x (R x v)) = R x v
    rw [hr,hz,sub_zero]
  intro x
  have hd: Disjoint (M x).range (R x).range:=by
    apply Submodule.disjoint_def.mpr
    rintro v hv ⟨w,rfl⟩
    exact ((hm.fix x _).mp hv).symm.trans (hz x w)
  have hl: (M x).range ⊔ (R x).range = (P x).range:=by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨w,rfl⟩
        exact (hp.fix _ _).mpr (he _ _)
      · rintro _ ⟨w,rfl⟩
        exact (hp.fix _ _).mpr (hr _ _)
    · rintro _ ⟨w,rfl⟩
      apply Submodule.mem_sup.mpr
      exact ⟨M x (P x w),⟨_,rfl⟩,R x w,⟨_,rfl⟩,add_sub_cancel _ _⟩
  have h:=Submodule.finrank_sup_add_finrank_inf_eq (M x).range (R x).range
  rw [hl,hd.eq_bot,finrank_bot,add_zero,hp.rk,hm.rk] at h
  exact (Nat.add_left_cancel h).symm
structure Cleave (P: X → V →L[ℂ] V) (p: Fin m → X → CPt V)
    (A: Fin m → X → V →L[ℂ] V): Prop where
  line: ∀ i,Continuous (p i)
  cont: ∀ i,Continuous (A i)
  mem: ∀ i x v,(p i x).val (A i x v) = A i x v
  inj: ∀ x v,P x v = v → (∀ i,A i x v = 0) → v = 0
variable [TopologicalSpace.MetrizableSpace X]
lemma Bdl.inj_act (hp: Bdl P (m+1)):
    Injective (act (Arrow.all (baseR_cont P))):=by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ projH_ext fun n ↦ ?_
  rw [map_zero]
  apply hp.inject (projH_pure n x)
  rw [act_proj,hx,map_zero]
lemma Bdl.cleave (hp: Bdl P m):
    ∃ (Y: Type) (_: TopologicalSpace Y) (_: TopologicalSpace.MetrizableSpace Y)
      (f: Y → X) (hf: Continuous f),
      Injective (act (Arrow.all hf)) ∧ ∃ p: Fin m → Y → CPt V,∃ A,Cleave (P ∘ f) p A:=by
  induction m generalizing X with
  | zero =>
    refine ⟨X,inferInstance,inferInstance,id,continuous_id,?_,Fin.elim0,Fin.elim0,?_,?_,?_,?_⟩
    · intro a b e
      rwa [act_id _ (fun _ _ ↦ rfl),act_id _ (fun _ _ ↦ rfl)] at e
    · exact fun i ↦ i.elim0
    · exact fun i ↦ i.elim0
    · exact fun i ↦ i.elim0
    intro x v hv _
    have h: v ∈ (P x).range:=(hp.fix x v).mpr hv
    rw [Submodule.finrank_eq_zero.mp (hp.rk x)] at h
    exact h
  | succ m ih =>
    let u:=baseR P
    let p: ProjR P → CPt V:=fun z ↦ z.val.2
    have hu: Continuous u:=baseR_cont _
    have hq: Continuous p:=continuous_subtype_val.snd
    have ht: Bdl (P ∘ u) (1+m):=(add_comm m 1) ▸ hp.pull hu
    have hm:=cp_bd.pull hq
    let R (x: ProjR P):=P (u x) - (p x).val ∘L P (u x)
    have hr: Bdl R m:=ht.difference hm fun x v ↦ by
      change P _ ((p x).val v) = _
      rw [rep_apply,map_smul,show P (u x) (rep (p x)) = rep (p x) from x.property]
    letI:=TopologicalSpace.metrizableSpaceMetric X
    have: TopologicalSpace.MetrizableSpace (ProjR P):=inferInstance
    obtain ⟨Y,ty,my,g,hg,hg',q,A,h⟩:=ih hr
    refine ⟨Y,ty,my,u ∘ g,hu.comp hg,?_,Fin.cons (p ∘ g) q,
      Fin.cons (fun y ↦ (p (g y)).val) (fun i y ↦ A i y ∘L R (g y)),?_,?_,?_,?_⟩
    · intro a b e
      exact hp.inj_act (hg' (by rw [act_comp,act_comp]; exact e))
    · exact Fin.cases (hq.comp hg) h.line
    · exact Fin.cases (hm.cont.comp hg) (fun i ↦ (h.cont i).clm_comp (hr.cont.comp hg))
    · exact Fin.cases (fun y ↦ hm.idem _) (fun i y v ↦ h.mem i y _)
    · intro y v hv hz
      have he:=h.inj y _ (hr.idem _ v) fun i ↦ hz i.succ
      change P (u (g y)) v - (p (g y)).val (P (u (g y)) v) = 0 at he
      rwa [show P (u (g y)) v = v from hv,show (p (g y)).val v = 0 from hz 0,sub_zero] at he
lemma inj_eact {f: Y → X} {hf: Continuous f} (hi: Injective (act (Arrow.all hf))):
    Injective (eact hf):=fun _ _ e ↦ incE_inj _ (hi (congrArg (incE Y) e))
variable {p: Fin (m+1) → X → CPt V} {A: Fin (m+1) → X → V →L[ℂ] V}
lemma Cleave.sum (h: Cleave P p A) (hp: Bdl P (m+1)) (k: ℕ):
    hp.s k = ∑ i,rootR (rep_line.comp (h.line i)) ^ k:=
  hp.s_lines (Fintype.card_fin _) (fun i ↦ rep_line.comp (h.line i)) h.cont
    (fun i x v _ ↦ ⟨_,(h.mem _ _ _).symm.trans (rep_apply _ _)⟩) h.inj k
lemma Bdl.s_pure (hp: Bdl P (m+1)) (k: ℕ):
    pureH (2*k) (incE X (hp.s k)):=by
  obtain ⟨Y,ty,my,f,hf,hi,p,A,h⟩:=hp.cleave
  have he: pureH (2*k) (act (Arrow.all hf) (incE X (hp.s k))):=by
    rw [← incE_act hf,← hp.s_pull hf,h.sum,map_sum]
    apply pure_sum
    intro i
    rw [map_pow,rootR,incE_evn]
    exact (rep_line.comp (h.line i)).pure.pow _
  have eq:=he.proj (2*k)
  rw [← act_proj,if_pos rfl] at eq
  exact hi eq ▸ projH_pure (2*k) _
variable {W U: Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
def homV (v: V) (w: W): V →L[ℂ] W:=
  (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight w
lemma homV_apply (v u: V) (w: W): homV v w u = rat v u • w:=by
  simp [homV,rat,div_eq_inv_mul,smul_smul]
lemma homV_self {v: V} (h: v ≠ 0) (w: W): homV v w v = w:=by
  rw [homV_apply,rat_self h,one_smul]
lemma homV_ne {v: V} {w: W} (h: v ≠ 0) (g: w ≠ 0): homV v w ≠ 0:=by
  intro e
  exact g ((homV_self h w).symm.trans (DFunLike.congr_fun e v))
variable {v: X → V} {w: X → W} {a b: X → ℂ} {x: X}
    {e: (V →L[ℂ] W) →L[ℂ] U}
lemma StepR.hom (h: StepR x v a) (k: StepR x w b) (he: Injective e):
    StepR x (fun y ↦ e (homV (v y) (w y))) (b/a):=by
  refine ⟨fun hz ↦ homV_ne h.1 k.1 (he (hz.trans (map_zero e).symm)),
    (k.2.1.and h.2.1).mono (fun _ g ↦ div_ne_zero g.1 g.2),?_⟩
  simp only [← map_smul]
  apply e.continuous.continuousAt.comp
  apply continuousAt_clm_apply.mpr
  intro u
  have hu:=rat_cont h.2.2 (continuousAt_const (y:=u))
    (smul_ne_zero (inv_ne_zero h.2.1.self_of_nhds) h.1)
  apply (hu.smul k.2.2).congr
  filter_upwards [h.2.1] with y hy
  change rat ((a y)⁻¹ • v y) u • (b y)⁻¹ • w y = _
  rw [ContinuousLinearMap.smul_apply,homV_apply,smul_smul,smul_smul,Pi.div_apply]
  have hh: rat ((a y)⁻¹ • v y) u = rat (v y) u * a y:=by
    simpa using rat_smul (b:=1) (inv_ne_zero hy) (v y) u
  rw [hh,inv_div,div_eq_mul_inv]
  congr 1
  ring
lemma LineR.hom (h: LineR univ v) (k: LineR univ w) (he: Injective e):
    LineR univ (fun y ↦ e (homV (v y) (w y))):=by
  intro y hy
  obtain ⟨a,ha⟩:=h y hy
  obtain ⟨b,hb⟩:=k y hy
  exact ⟨_,ha.hom hb he⟩
lemma root_hom (h: LineR univ v) (k: LineR univ w) (he: Injective e):
    rootR (h.hom k he) = rootR k - rootR h:=by
  rw [eq_sub_iff_add_eq]
  apply incE_inj
  simp only [map_add,rootR,incE_evn,firstR,← curl_mul (h.hom k he).flat h.flat]
  apply curl_compare ((h.hom k he).flat.mul h.flat) k.flat (v:=fun _ ↦ 1)
  intro y hy
  obtain ⟨a,ha⟩:=h y hy
  obtain ⟨b,hb⟩:=k y hy
  have ht:=(((ha.hom hb he).gauge.mul ha.gauge).div hb.gauge).2
  refine ⟨Eventually.of_forall (fun _ ↦ one_ne_zero),ht.congr' ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually (ha.2.1.and hb.2.1),
    continuous_snd.continuousAt.eventually (ha.2.1.and hb.2.1)] with p h1 h2
  simp only [Pi.div_apply,Pi.mul_apply,div_mul_cancel₀ _ h1.1,div_mul_cancel₀ _ h2.1,
    div_self h1.2,div_self h2.2]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    {W: Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {d r a: ℕ}
    {D: Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {V W: Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Nontrivial W] {n r k u v d: ℕ}
    {D: Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {ι: Type} [Fintype ι]
def prod_space {𝕜 M N: Type} [Field 𝕜] [AddCommGroup M] [AddCommGroup N] [Module 𝕜 M]
    [Module 𝕜 N] (L: Submodule 𝕜 M) (R: Submodule 𝕜 N):
    L.prod R ≃ₗ[𝕜] L × R where
  toFun x:=(⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x:=⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma prod_space_rank {𝕜 M N: Type} [Field 𝕜] [AddCommGroup M] [AddCommGroup N] [Module 𝕜 M]
    [Module 𝕜 N] [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (L: Submodule 𝕜 M) (R: Submodule 𝕜 N):
    finrank 𝕜 (L.prod R) = finrank 𝕜 L + finrank 𝕜 R:=by
  rw [(prod_space L R).finrank_eq,finrank_prod]
variable [NeZero n]
variable {H: Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
structure CParts (M: X → Submodule ℂ H) (w: ι → EH X)
    (A: ι → X → H →L[ℂ] H): Prop where
  rank: ∀ x,finrank ℂ (M x) = Fintype.card ι
  cont: ∀ i,Continuous (A i)
  inj: ∀ x a,a ∈ M x → (∀ i,A i x a = 0) → a = 0
  line: ∀ n,∀ e: H →L[ℂ] CSpace n,Injective e → ∀ i,
    ∃ z: X → CSpace n,∃ hz: LineR univ z,rootR hz = w i ∧
      ∀ x a,a ∈ M x → ∃ b: ℂ,e (A i x a) = b • z x
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  {ι κ: Type} [Fintype ι] [Fintype κ]
  {H J: Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup J] [NormedSpace ℂ J] [FiniteDimensional ℂ J]
lemma CParts.prod {M: X → Submodule ℂ H} {N: X → Submodule ℂ J}
    {w: ι → EH X} {z: κ → EH X} {A B} (h: CParts M w A) (g: CParts N z B):
    ∃ T,CParts (fun x ↦ (M x).prod (N x)) (Sum.elim w z) T:=by
  let l:=ContinuousLinearMap.inl ℂ H J
  let r:=ContinuousLinearMap.inr ℂ H J
  have hl: Injective l:=fun _ _ e ↦ congrArg Prod.fst e
  have hr: Injective r:=fun _ _ e ↦ congrArg Prod.snd e
  refine ⟨Sum.elim (fun i x ↦ l ∘L A i x ∘L ContinuousLinearMap.fst ℂ H J)
    (fun i x ↦ r ∘L B i x ∘L ContinuousLinearMap.snd ℂ H J),?_,?_,?_,?_⟩
  · intro x
    rw [prod_space_rank,h.rank,g.rank,Fintype.card_sum]
  · rintro (i|i)
    · exact continuous_const.clm_comp ((h.cont i).clm_comp continuous_const)
    exact continuous_const.clm_comp ((g.cont i).clm_comp continuous_const)
  · intro x a ha he
    exact Prod.ext (h.inj x a.1 ha.1 (fun i ↦ congrArg Prod.fst (he (.inl i))))
      (g.inj x a.2 ha.2 (fun i ↦ congrArg Prod.snd (he (.inr i))))
  · rintro n e hi (i|i)
    · obtain ⟨v,hv,he,hm⟩:=h.line _ (e ∘L l) (hi.comp hl) i
      exact ⟨v,hv,he,fun x a ha ↦ hm x a.1 ha.1⟩
    obtain ⟨v,hv,he,hm⟩:=g.line _ (e ∘L r) (hi.comp hr) i
    exact ⟨v,hv,he,fun x a ha ↦ hm x a.2 ha.2⟩
variable {K: ι → Type} [∀ i,NormedAddCommGroup (K i)] [∀ i,NormedSpace ℂ (K i)]
    [∀ i,FiniteDimensional ℂ (K i)] {I: ι → Type} [∀ i,Fintype (I i)]
def pi_space (M: ∀ i,Submodule ℂ (K i)):
    (Submodule.pi univ M) ≃ₗ[ℂ] (∀ i,M i) where
  toFun x i:=⟨x.val i,x.property i trivial⟩
  invFun x:=⟨fun i ↦ (x i).val,fun i _ ↦ (x i).property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma CParts.pi {M: ∀ i,X → Submodule ℂ (K i)} {w: ∀ i,I i → EH X}
    (h: ∀ i,∃ A,CParts (M i) (w i) A):
    ∃ T,CParts (fun x ↦ Submodule.pi univ (fun i ↦ M i x))
      (fun a: Σ i,I i ↦ w a.1 a.2) T:=by
  classical
  choose A ha using h
  let l:=ContinuousLinearMap.single ℂ K
  have hl (i): Injective (l i):=fun a b e ↦ by
    simpa [l] using congrFun e i
  refine ⟨fun a x ↦ l a.1 ∘L A a.1 a.2 x ∘L ContinuousLinearMap.proj a.1,?_,?_,?_,?_⟩
  · intro x
    rw [(pi_space _).finrank_eq,finrank_pi_fintype,Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ (ha i).rank _
  · exact fun a ↦ continuous_const.clm_comp (((ha _).cont a.2).clm_comp continuous_const)
  · intro x a hm he
    exact funext fun i ↦ (ha i).inj x (a i) (hm i trivial) fun j ↦
      hl i ((he ⟨i,j⟩).trans (map_zero (l i)).symm)
  · rintro n e hi ⟨i,j⟩
    obtain ⟨v,hv,he,hm⟩:=(ha i).line _ (e ∘L l i) (hi.comp (hl i)) j
    exact ⟨v,hv,he,fun x a hx ↦ hm x (a i) (hx i trivial)⟩
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {m: ℕ} {P: X → V →L[ℂ] V} {b: X → CPt V}
def fibH (P: V →L[ℂ] V) (b: CPt V): Submodule ℂ (V →L[ℂ] V) where
  carrier:={w | P ∘L w ∘L b.val = w}
  zero_mem':=by simp
  add_mem':=by
    intro a c ha hc
    change P ∘L (a + c) ∘L b.val = _
    rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
      show P ∘L a ∘L b.val = a from ha,show P ∘L c ∘L b.val = c from hc]
  smul_mem':=by
    intro a c hc
    change P ∘L (a • c) ∘L b.val = _
    rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
      show P ∘L c ∘L b.val = c from hc]
lemma fibH_val {P: V →L[ℂ] V} {b: CPt V} {w: V →L[ℂ] V}
    (hw: w ∈ fibH P b): P (w (rep b)) = w (rep b):=by
  have h:=DFunLike.congr_fun (show P ∘L w ∘L b.val = w from hw) (rep b)
  simpa only [ContinuousLinearMap.comp_apply,rep_fix] using h
lemma fibH_eq {P: V →L[ℂ] V} {b: CPt V} {w: V →L[ℂ] V}
    (hw: w ∈ fibH P b) (u: V): w u = rat (rep b) u • w (rep b):=by
  have h:=DFunLike.congr_fun (show P ∘L w ∘L b.val = w from hw) u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rep_apply,
    map_smul,map_smul,fibH_val hw] at h
  exact h.symm
lemma Bdl.fibH_rank (hp: Bdl P m) (x: X) (b: CPt V): finrank ℂ (fibH (P x) b) = m:=by
  let t:=(ContinuousLinearMap.apply ℂ V (rep b)).toLinearMap
  let T:=(t.comp (fibH (P x) b).subtype).codRestrict (P x).range
    (fun w ↦ ⟨_,fibH_val w.property⟩)
  have ht: Bijective T:=by
    constructor
    · refine (injective_iff_map_eq_zero T).mpr ?_
      intro w h
      have he: w.val (rep b) = 0:=congrArg Subtype.val h
      apply Subtype.ext
      ext u
      rw [fibH_eq w.property,he,smul_zero]
      rfl
    intro v
    have he: homV (rep b) v.val ∈ fibH (P x) b:=by
      change P x ∘L _ ∘L b.val = _
      ext u
      simp only [ContinuousLinearMap.comp_apply,rep_apply,map_smul,homV_self (rep_ne _),
        (hp.fix x _).mp v.property,homV_apply]
    exact ⟨⟨_,he⟩,Subtype.ext (homV_self (rep_ne _) _)⟩
  exact (LinearEquiv.ofBijective T ht).finrank_eq.trans (hp.rk x)
lemma CParts.hom (hp: Bdl P m) (hb: Continuous b)
    {v: Fin m → X → V} (hv: ∀ i,LineR univ (v i))
    {A: Fin m → X → V →L[ℂ] V} (ha: ∀ i,Continuous (A i))
    (hm: ∀ i x u,∃ a: ℂ,A i x u = a • v i x)
    (hi: ∀ x u,P x u = u → (∀ i,A i x u = 0) → u = 0):
    ∃ T,CParts (fun x ↦ fibH (P x) (b x))
      (fun i ↦ rootR (hv i) - rootR (rep_line.comp hb)) T:=by
  refine ⟨fun i x ↦ ContinuousLinearMap.compL ℂ V V V (A i x),?_,?_,?_,?_⟩
  · intro x
    rw [hp.fibH_rank,Fintype.card_fin]
  · exact fun i ↦ (ContinuousLinearMap.compL ℂ V V V).continuous.comp (ha i)
  · intro x w hw he
    have hz:=hi x _ (fibH_val hw) fun i ↦ DFunLike.congr_fun (he i) (rep (b x))
    exact ContinuousLinearMap.ext fun u ↦ by rw [fibH_eq hw,hz,smul_zero]; rfl
  · intro n e he i
    refine ⟨_,(rep_line.comp hb).hom (hv i) he,root_hom _ _ he,?_⟩
    intro x w hw
    obtain ⟨a,ha⟩:=hm i x (w (rep (b x)))
    refine ⟨a,?_⟩
    rw [← map_smul]
    apply congrArg e
    ext u
    change A i x (w u) = a • homV (rep (b x)) (v i x) u
    rw [fibH_eq hw,map_smul,ha,homV_apply,smul_comm]
lemma Cleave.parts (hp: Bdl P m) (hb: Continuous b)
    {p: Fin m → X → CPt V} {A} (h: Cleave P p A):
    ∃ T,CParts (fun x ↦ fibH (P x) (b x))
      (fun i ↦ rootR (rep_line.comp (h.line i)) - rootR (rep_line.comp hb)) T:=
  CParts.hom hp hb _ h.cont
    (fun i x u ↦ ⟨_,(h.mem i x u).symm.trans (rep_apply (p i x) _)⟩) h.inj
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    {ι: Type} [Fintype ι]
    {W: ι → Type} [∀ i,NormedAddCommGroup (W i)] [∀ i,InnerProductSpace ℂ (W i)]
    [∀ i,FiniteDimensional ℂ (W i)] [∀ i,Nontrivial (W i)]
    {P: X → V →L[ℂ] V} {b: X → CPt V} {p: ∀ i,X → CPt (W i)}
    {D: Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {U: Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [Nontrivial U] {g: X → IdemR D} {d u v m k: ℕ}
abbrev HSpace (V: Type) [NormedAddCommGroup V] [NormedSpace ℂ V]:=
  (V →L[ℂ] V) × ∀ i,W i →L[ℂ] W i
variable {T: X → D × E u →L[ℝ] HSpace (W:=W) V × E v}
instance (X: Type) [TopologicalSpace X]: Algebra ℚ (EH X):=
  Algebra.compHom _ (algebraMap ℚ ℝ)
instance (X: Type) [TopologicalSpace X]: IsScalarTower ℚ ℝ (EH X):=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Polynomial
section
variable {R: Type} [CommRing R] {c r: ℕ}
lemma newt_binom (b: R) (hc: 0 < c):
    newt (Polynomial.X^c - C b) c = c • b:=by
  cases subsingleton_or_nontrivial R with
  | inl => exact Subsingleton.elim _ _
  | inr =>
    have hm:=monic_X_pow_sub_C b hc.ne'
    have hl: (C (c • b) * Polynomial.X^(c-1)).degree < (Polynomial.X^c - C b).degree:=by
      rw [degree_eq_natDegree hm.ne_zero,natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast (show c-1<c by omega))
    have he: remN (Polynomial.X^c - C b) c = C (c • b) * Polynomial.X^(c-1):=by
      conv => rhs; rw [← (modByMonic_eq_self_iff hm).mpr hl]
      apply modByMonic_eq_of_dvd_sub hm
      rw [map_sub,derivative_C,sub_zero,derivative_X_pow,nsmul_eq_mul,map_mul]
      exact ⟨C (c: R) * Polynomial.X^(c-1),by ring⟩
    rw [newt,he,natDegree_X_pow_sub_C]
    cases c with
    | zero => omega
    | succ c => simp only [coeff_X_mul,Nat.add_sub_cancel,coeff_C_mul_X_pow,if_true]
lemma newt_sparse (b: R) (hc: 0 < c) (hr: c ≤ r):
    newt (Polynomial.X^r - C b * Polynomial.X^(r-c)) c = c • b:=by
  rw [show (Polynomial.X^r - C b * Polynomial.X^(r-c)) =
        (Polynomial.X^c - C b) * Polynomial.X^(r-c) by
          rw [sub_mul,← pow_add,Nat.add_sub_of_le hr],
      newt_mul (monic_X_pow_sub_C b hc.ne') (monic_X_pow _),newt_X_pow _ _ hc,
      add_zero,newt_binom b hc]
end
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
  {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]
  {P: X → V →L[ℂ] V} {r c: ℕ}
def OnlyH (X: Type) [TopologicalSpace X] (c: ℕ): Prop:=
  ∀ i: ℕ,i ≠ 0 → i ≠ c → ∀ a: EH X,pureH (2*i) (incE _ a) → a = 0
lemma sphere_only (U: Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (hc: 0 < c) (hd: Module.finrank ℝ U = 2*c+1):
    OnlyH (↥(punct U)) c:=by
  intro i hi hn a ha
  let χ: Arrow (univ: Set (↥(punct U))) (punct U) Subtype.val:=
    ⟨isOpen_univ,continuous_subtype_val.continuousOn,fun x _ ↦ x.property⟩
  have he: IsoH (2*i) χ:=isoH_subtype _ (punct_open U) (Subset.refl _) isOpen_univ
    (fun x ↦ ⟨fun _ ↦ x.property,fun _ ↦ trivial⟩)
  obtain ⟨b,⟨hb,e⟩,_⟩:=he le_rfl ha
  apply incE_inj
  rw [map_zero,← e]
  obtain ⟨z,hz⟩:=sphere_dim hd
  rw [show 2*c = 2*c-1+1 by omega] at hz
  rw [show 2*i = 2*i-1+1 by omega] at hb
  rw [(hz.span hb).1 (by omega),map_zero]
lemma OnlyH.char (h: OnlyH X c) (hp: Bdl P (r+1)) (hc: 0 < c) (hr: c ≤ r+1):
    hp.charR = Polynomial.X^(r+1) - C (hp.coefs ⟨r+1-c,by omega⟩) * Polynomial.X^(r+1-c):=by
  unfold Bdl.charR
  rw [Finset.sum_eq_single (⟨r+1-c,by omega⟩: Fin (r+1))]
  · intro i _ hi
    have hi': i.val ≠ r+1-c:=fun e ↦ hi (Fin.ext e)
    rw [h _ (by omega: r+1-i.val ≠ 0) (by omega) _ (hp.coefs_pure i),map_zero,zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim
lemma OnlyH.schar (h: OnlyH X c) (hp: Bdl P (r+1)) (hc: 0 < c) (hr: c ≤ r+1):
    hp.charR = Polynomial.X^(r+1) - C ((c:ℚ)⁻¹ • hp.s c) * Polynomial.X^(r+1-c):=by
  rw [Bdl.s,h.char hp hc hr,newt_sparse _ hc hr,← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by exact_mod_cast hc.ne': (c:ℚ) ≠ 0)]
lemma OnlyH.data (h: OnlyH X c) (hp: Bdl P (r+1)) (hc: 0 < c):
    hp.s c * hp.s c = 0 ∧ ∀ i,i ≠ 0 → i ≠ c → hp.s i = 0:=by
  refine ⟨h (c+c) (by omega) (by omega) _ ?_,fun i hi hn ↦ h _ hi hn _ (hp.s_pure i)⟩
  rw [map_mul]
  exact (hp.s_pure c).mul (hp.s_pure c) (by omega)
lemma sparse_pull {Q: Y → V →L[ℂ] V} (h: OnlyH Y c)
    (hp: Bdl P (r+1)) (hq: Bdl Q (r+1)) {f: X → Y} (hf: Continuous f)
    (he: ∀ x,P x = Q (f x)) (hc: 0 < c) (hr: c ≤ r+1):
    (hp.s c * hp.s c = 0 ∧ ∀ i,i ≠ 0 → i ≠ c → hp.s i = 0) ∧
    exi P ^ (r+1) = (c:ℚ)⁻¹ • (epR P (hp.s c) * exi P ^ (r+1-c)):=by
  obtain rfl: P = Q ∘ f:=funext he
  obtain ⟨hz,hs⟩:=h.data hq hc
  have aux (k: ℕ): hp.s k = eact hf (hq.s k):=hq.s_pull hf k
  refine ⟨⟨by rw [aux,← map_mul,hz,map_zero],fun i hi hn ↦ by rw [aux,hs i hi hn,map_zero]⟩,?_⟩
  have e:=hp.subst_self
  unfold Bdl.substR at e
  have eq: hp.charR = (hq.charR.map (eact hf).toRingHom):=(hq.charR_pull hf).symm
  rw [eq,h.schar hq hc hr,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow,Polynomial.map_X,map_C,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_pow,
    eval₂_X,eval₂_C] at e
  rw [aux,← Rat.cast_smul_eq_qsmul ℝ,← smul_mul_assoc,← map_smul,← map_smul]
  exact sub_eq_zero.mp (by simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    ← Rat.cast_smul_eq_qsmul ℝ] using e)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {V U W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [Nontrivial U] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W]
    {P Q: X → V →L[ℂ] V} {R: X → U →L[ℂ] U} {a b d k: ℕ}
lemma prodOp_apply (p: V →L[ℂ] V) (q: U →L[ℂ] U) (z: V × U):
    p.prodMap q z = (p z.1,q z.2):=rfl
def sumOp (f: W →L[ℂ] V × U) (g: V × U →L[ℂ] W) (p: V →L[ℂ] V)
    (q: U →L[ℂ] U): W →L[ℂ] W:=g ∘L p.prodMap q ∘L f
lemma sumOp_bd (hp: Bdl P a) (hr: Bdl R b) {F: X → W →L[ℂ] V × U}
    {G: X → V × U →L[ℂ] W} (hf: Continuous F) (hg: Continuous G)
    (hfg: ∀ x,LeftInverse (F x) (G x)) (hd: d = a+b):
    Bdl (fun x ↦ sumOp (F x) (G x) (P x) (R x)) d:=by
  refine ⟨hg.clm_comp (((ContinuousLinearMap.prodMapL ℂ V V U U).continuous.comp
    (hp.cont.prodMk hr.cont)).clm_comp hf),?_,?_⟩
  · intro x v
    simp only [sumOp,ContinuousLinearMap.comp_apply,hfg x _,prodOp_apply,
      hp.idem,hr.idem]
  intro x
  let H:=(P x).toLinearMap.prodMap (R x).toLinearMap
  let L:=(G x).toLinearMap.comp H.range.subtype
  have hi: Injective L:=fun _ _ h ↦ Subtype.ext ((hfg x).injective h)
  have he: (sumOp (F x) (G x) (P x) (R x)).range = L.range:=by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨⟨H (F x z),⟨_,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨_,z,rfl⟩,rfl⟩
      refine ⟨G x z,?_⟩
      change G x (H (F x (G x z))) = G x (H z)
      rw [hfg x z]
  rw [he,LinearMap.finrank_range_of_inj hi,show H.range = _ from LinearMap.range_prodMap _ _,
    prod_space_rank,hp.rk,hr.rk,hd]
lemma sumOp_s (hp: Bdl P (a+1)) (hr: Bdl R (b+1)) {F: X → W →L[ℂ] V × U}
    {G: X → V × U →L[ℂ] W} (hf: Continuous F) (hg: Continuous G)
    (hfg: ∀ x,LeftInverse (F x) (G x)) (hd: d+1 = a+1+(b+1)) (k: ℕ):
    (sumOp_bd hp hr hf hg hfg hd).s k = hp.s k + hr.s k:=by
  let ht:=sumOp_bd hp hr hf hg hfg hd
  let T:=fun x ↦ ContinuousLinearMap.fst ℂ V U ∘L F x
  let S:=fun x ↦ ContinuousLinearMap.snd ℂ V U ∘L F x
  have h (x v) (hv: sumOp (F x) (G x) (P x) (R x) v = v):
      (P x (T x v),R x (S x v)) = F x v:=by
    exact ((hfg x) _).symm.trans (congrArg (F x) hv)
  have he:=hp.whitney hr ht hd (T:=T) (S:=S) (continuous_const.clm_comp hf)
    (continuous_const.clm_comp hf) (fun x v hv ↦ congrArg Prod.fst (h x v hv))
    (fun x v hv ↦ congrArg Prod.snd (h x v hv)) (by
      intro x v hv hl hs
      have he: F x v = 0:=Prod.ext hl hs
      rw [← hv]
      simp only [sumOp,ContinuousLinearMap.comp_apply,he,map_zero])
  rw [Bdl.s,he,newt_mul hp.monic hr.monic]
  rfl
def swapOp (p: V →L[ℂ] V): V × V →L[ℂ] V × V:=
  p.prodMap p + (1-p).prodMap (1-p) ∘L (ContinuousLinearEquiv.prodComm ℂ V V).toContinuousLinearMap
lemma swapOp_val (p: V →L[ℂ] V) (z: V × V):
    swapOp p z = (p z.1 + (z.2-p z.2),p z.2 + (z.1-p z.1)):=rfl
lemma swapOp_sq (p: V →L[ℂ] V) (h: ∀ v,p (p v) = p v):
    LeftInverse (swapOp p) (swapOp p):=by
  intro z
  simp only [swapOp_val,map_add,map_sub,h,sub_self,add_zero]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)
def deltaOp (e: W ≃L[ℂ] V × V) (p q: V →L[ℂ] V):=
  sumOp (swapOp q ∘L e.toContinuousLinearMap)
    (e.symm.toContinuousLinearMap ∘L swapOp q) p (1-q)
lemma deltaOp_same (e: W ≃L[ℂ] V × V) (p: V →L[ℂ] V) (h: ∀ v,p (p v) = p v):
    deltaOp e p p = e.symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.inl ℂ V V) ∘L (ContinuousLinearMap.fst ℂ V V) ∘L
        e.toContinuousLinearMap:=by
  ext1 w
  simp only [deltaOp,sumOp,ContinuousLinearMap.comp_apply,swapOp_val,
    prodOp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,map_add,map_sub,h,sub_self,add_zero,sub_zero]
  apply congrArg e.symm
  change _ = ((e w).1,0)
  apply Prod.ext <;> dsimp <;> simp
section
variable {Z A B C: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
lemma difOp {F: Z → B →L[ℂ] C} {G: Z → A →L[ℂ] B} (hf: ContDiff ℝ ∞ F)
    (hg: ContDiff ℝ ∞ G): ContDiff ℝ ∞ (fun x ↦ F x ∘L G x):=by
  have hl: ContDiff ℂ ∞ (fun z: (B →L[ℂ] C) × (A →L[ℂ] B) ↦ z.1 ∘L z.2):=
    contDiff_fst.clm_comp contDiff_snd
  exact (hl.restrict_scalars ℝ).comp (hf.prodMk hg)
lemma sumOp_sm {F: Z → W →L[ℂ] V × U} {G: Z → V × U →L[ℂ] W}
    {p: Z → V →L[ℂ] V} {q: Z → U →L[ℂ] U}
    (hf: ContDiff ℝ ∞ F) (hg: ContDiff ℝ ∞ G)
    (hp: ContDiff ℝ ∞ p) (hq: ContDiff ℝ ∞ q):
    ContDiff ℝ ∞ (fun x ↦ sumOp (F x) (G x) (p x) (q x)):=by
  have hl: ContDiff ℂ ∞ (ContinuousLinearMap.prodMapL ℂ V V U U):=
    ContinuousLinearMap.contDiff (𝕜:=ℂ) (E:=(V →L[ℂ] V) × (U →L[ℂ] U))
      (F:=V × U →L[ℂ] V × U) (ContinuousLinearMap.prodMapL ℂ V V U U)
  exact difOp hg (difOp ((hl.restrict_scalars ℝ).comp (hp.prodMk hq)) hf)
lemma swapOp_sm: ContDiff ℝ ∞ (swapOp (V:=V)):=by
  let L:=(ContinuousLinearMap.prodMapL ℂ V V V V).restrictScalars ℝ
  have h: ContDiff ℝ ∞ (fun x: V →L[ℂ] V ↦ 1-x):=contDiff_const.sub contDiff_id
  exact (L.contDiff.comp (contDiff_id.prodMk contDiff_id)).add
    (difOp (L.contDiff.comp (h.prodMk h)) contDiff_const)
lemma deltaOp_sm (e: W ≃L[ℂ] V × V) {p q: Z → V →L[ℂ] V}
    (hp: ContDiff ℝ ∞ p) (hq: ContDiff ℝ ∞ q):
    ContDiff ℝ ∞ (fun x ↦ deltaOp e (p x) (q x)):=
  sumOp_sm (difOp (swapOp_sm.comp hq) contDiff_const)
    (difOp contDiff_const (swapOp_sm.comp hq)) hp (contDiff_const.sub hq)
end
lemma Bdl.complementB (h: Bdl P a) (hd: finrank ℂ V = a+b):
    Bdl (fun x ↦ 1-P x) b:=by
  have t: Bdl (fun _: X ↦ ContinuousLinearMap.id ℂ V) (a+b):=
    hd ▸ (Bdl.trivial (X:=X) (V:=V))
  exact t.difference h fun _ _ ↦ rfl
lemma Bdl.complement_s (h: Bdl P (a+1)) (hd: finrank ℂ V = a+1+(b+1))
    (hk: 0 < k): (h.complementB hd).s k = -h.s k:=by
  have t: Bdl (fun _: X ↦ ContinuousLinearMap.id ℂ V) (a+1+(b+1)):=
    hd ▸ (Bdl.trivial (X:=X) (V:=V))
  have g:=h.complementB hd
  have hw:=h.whitney g t rfl h.cont g.cont (fun x _ _ ↦ h.idem _ _)
    (fun x _ _ ↦ g.idem _ _) (by
      intro x v _ hv he
      change v - P x v = 0 at he
      rwa [hv,sub_zero] at he)
  have hs:=t.s_const hk
  rw [Bdl.s,hw,newt_mul h.monic g.monic] at hs
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs)
lemma deltaOp_bd (e: W ≃L[ℂ] V × V) (hp: Bdl P a) (hq: Bdl Q a)
    (hd: finrank ℂ V = a+b):
    Bdl (fun x ↦ deltaOp e (P x) (Q x)) (a+b):=
  sumOp_bd hp (hq.complementB hd)
    (F:=fun x ↦ swapOp (Q x) ∘L e.toContinuousLinearMap)
    (G:=fun x ↦ e.symm.toContinuousLinearMap ∘L swapOp (Q x))
    (((swapOp_sm (V:=V)).continuous.comp hq.cont).clm_comp continuous_const)
    (continuous_const.clm_comp ((swapOp_sm (V:=V)).continuous.comp hq.cont))
    (fun x z ↦ by
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply,Function.comp_apply,swapOp_sq _ (hq.idem x) z]) rfl
lemma deltaOp_s (e: W ≃L[ℂ] V × V) (hp: Bdl P (a+1)) (hq: Bdl Q (a+1))
    (hd: finrank ℂ V = a+1+(b+1)) (hk: 0 < k):
    (deltaOp_bd e hp hq hd).s k = hp.s k - hq.s k:=by
  rw [sub_eq_add_neg,← hq.complement_s hd hk]
  exact sumOp_s hp (hq.complementB hd)
    (((swapOp_sm (V:=V)).continuous.comp hq.cont).clm_comp (continuous_const (y:=e.toContinuousLinearMap)))
    ((continuous_const (y:=e.symm.toContinuousLinearMap)).clm_comp
      ((swapOp_sm (V:=V)).continuous.comp hq.cont))
    (fun x z ↦ by
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply,Function.comp_apply,swapOp_sq _ (hq.idem x) z]) rfl k
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {V U W: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] [Nontrivial U] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W]
    {P Q: X → V →L[ℂ] V} {R: X → U →L[ℂ] U} {a b d k: ℕ}
def twistOp (e: W ≃L[ℂ] (U →L[ℂ] V)) (p: V →L[ℂ] V) (q: U →L[ℂ] U):=
  e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.compL ℂ U V V p ∘L
    (ContinuousLinearMap.compL ℂ U U V).flip q ∘L e.toContinuousLinearMap
lemma twistOp_val (e: W ≃L[ℂ] (U →L[ℂ] V)) (p: V →L[ℂ] V) (q: U →L[ℂ] U) (w: W):
    e (twistOp e p q w) = p ∘L e w ∘L q:=
  e.apply_symm_apply _
lemma twistOp_sm {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e: W ≃L[ℂ] (U →L[ℂ] V)) {p: Z → V →L[ℂ] V} {q: Z → U →L[ℂ] U}
    (hp: ContDiff ℝ ∞ p) (hq: ContDiff ℝ ∞ q):
    ContDiff ℝ ∞ (fun z ↦ twistOp e (p z) (q z)):=by
  have hl: ContDiff ℂ ∞ (ContinuousLinearMap.compL ℂ U V V):=
    ContinuousLinearMap.contDiff (𝕜:=ℂ) (E:=V →L[ℂ] V)
      (F:=(U →L[ℂ] V) →L[ℂ] U →L[ℂ] V) (ContinuousLinearMap.compL ℂ U V V)
  have hr: ContDiff ℂ ∞ (ContinuousLinearMap.compL ℂ U U V).flip:=
    ContinuousLinearMap.contDiff (𝕜:=ℂ) (E:=U →L[ℂ] U)
      (F:=(U →L[ℂ] V) →L[ℂ] U →L[ℂ] V) (ContinuousLinearMap.compL ℂ U U V).flip
  exact difOp contDiff_const (difOp ((hl.restrict_scalars ℝ).comp hp)
    (difOp ((hr.restrict_scalars ℝ).comp hq) contDiff_const))
variable {q: X → CPt U}
lemma twistOp_fix (e: W ≃L[ℂ] (U →L[ℂ] V)) (hp: Bdl P a)
    (x: X) (z: CPt U) (w: W) (hw: twistOp e (P x) z.val w = w):
    P x (e w (rep z)) = e w (rep z) ∧ ∀ v,e w v = rat (rep z) v • e w (rep z):=by
  have h:=twistOp_val e (P x) z.val w
  rw [hw] at h
  have he:=DFunLike.congr_fun h (rep z)
  simp only [ContinuousLinearMap.comp_apply,rep_fix] at he
  refine ⟨he.symm,fun v ↦ ?_⟩
  have t:=DFunLike.congr_fun h v
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rep_apply,
    map_smul,map_smul,← he] at t
lemma twistOp_bd (e: W ≃L[ℂ] (U →L[ℂ] V)) (hp: Bdl P a) (hq: Continuous q):
    Bdl (fun x ↦ twistOp e (P x) (q x).val) a:=by
  refine ⟨continuous_const.clm_comp (((ContinuousLinearMap.compL ℂ U V V).continuous.comp
    hp.cont).clm_comp (((ContinuousLinearMap.compL ℂ U U V).flip.continuous.comp
      (continuous_subtype_val.comp hq)).clm_comp continuous_const)),?_,?_⟩
  · intro x w
    apply e.injective
    ext v
    simp only [twistOp_val,ContinuousLinearMap.comp_apply,hp.idem,cp_bd.idem]
  intro x
  let t:=twistOp e (P x) (q x).val
  let l:=(ContinuousLinearMap.apply ℂ V (rep (q x))).toLinearMap.comp e.toLinearEquiv.toLinearMap
  have hf (w: t.range): t w.val = w.val:=by
    obtain ⟨_,u,rfl⟩:=w
    change t (t u) = t u
    apply e.injective
    ext v
    simp only [t,twistOp_val,ContinuousLinearMap.comp_apply,hp.idem,cp_bd.idem]
  let T:=(l.comp t.range.subtype).codRestrict (P x).range
    (fun w ↦ ⟨_,(twistOp_fix e hp _ _ _ (hf w)).1⟩)
  have ht: Bijective T:=by
    constructor
    · refine (injective_iff_map_eq_zero T).mpr ?_
      intro w h
      have he: e w.val (rep (q x)) = 0:=congrArg Subtype.val h
      apply Subtype.ext
      apply e.injective
      rw [Submodule.coe_zero,map_zero]
      ext v
      rw [(twistOp_fix e hp _ _ _ (hf w)).2,he,smul_zero]
      rfl
    intro v
    let w:=e.symm (homV (rep (q x)) v.val)
    have he: t w = w:=by
      apply e.injective
      ext u
      simp only [t,twistOp_val,w,ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearMap.comp_apply,rep_apply,map_smul,homV_self (rep_ne _),
        (hp.fix x _).mp v.property,homV_apply]
    refine ⟨⟨w,w,he⟩,Subtype.ext ?_⟩
    change e w (rep (q x)) = v.val
    rw [show e w = _ from e.apply_symm_apply _,homV_self (rep_ne _)]
  exact (LinearEquiv.ofBijective T ht).finrank_eq.trans (hp.rk x)
lemma sq_sub_pow {A: Type} [CommRing A] (x y: A) (hy: y^2 = 0) (k: ℕ):
    (x-y)^(k+1) = x^(k+1) - (k+1) • (x^k * y):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),ih,nsmul_eq_mul,nsmul_eq_mul,pow_succ _ (k+1)]
    simp only [Nat.cast_add,Nat.cast_one,pow_succ x]
    linear_combination ((k:A)+1) * x^k * hy
lemma twistOp_cleave (e: W ≃L[ℂ] (U →L[ℂ] V)) (hp: Bdl P (a+1)) (hq: Continuous q)
    {p: Fin (a+1) → X → CPt V} {A} (h: Cleave P p A) (k: ℕ):
    (twistOp_bd e hp hq).s k = ∑ i,
      (rootR (rep_line.comp (h.line i)) - rootR (rep_line.comp hq))^k:=by
  let l:=e.symm.toContinuousLinearMap
  let T i x:=l ∘L ContinuousLinearMap.compL ℂ U V V (A i x) ∘L e.toContinuousLinearMap
  have hl: Injective l:=e.symm.injective
  have ht (i): Continuous (T i):=continuous_const.clm_comp
    (((ContinuousLinearMap.compL ℂ U V V).continuous.comp (h.cont i)).clm_comp continuous_const)
  rw [(twistOp_bd e hp hq).s_lines (Fintype.card_fin _) (fun i ↦
    (rep_line.comp hq).hom (rep_line.comp (h.line i)) hl) ht]
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ k) (root_hom _ _ hl)
  · intro i x w hw
    let z:=A i x (e w (rep (q x)))
    have hz: z = rat (rep (p i x)) z • rep (p i x):=
      (h.mem i x _).symm.trans (rep_apply _ _)
    refine ⟨rat (rep (p i x)) z,?_⟩
    rw [← map_smul]
    apply congrArg l
    ext v
    change A i x (e w v) = rat (rep (p i x)) z • homV (rep (q x)) (rep (p i x)) v
    rw [(twistOp_fix e hp _ _ _ hw).2,map_smul,homV_apply,smul_comm]
    exact congrArg (rat (rep (q x)) v • ·) hz
  intro x w hw he
  have h0:=twistOp_fix e hp _ _ _ hw
  have hz:=h.inj x _ h0.1 fun i ↦ DFunLike.congr_fun
    (hl ((he i).trans (map_zero l).symm)) (rep (q x))
  apply e.injective
  rw [map_zero]
  ext v
  rw [h0.2,hz,smul_zero]
  rfl
lemma twistOp_s (e: W ≃L[ℂ] (U →L[ℂ] V)) (hp: Bdl P (a+1)) (hq: Continuous q)
    (hz: rootR (rep_line.comp hq)^2 = 0) (k: ℕ):
    (twistOp_bd e hp hq).s (k+1) = hp.s (k+1) - (k+1) • (hp.s k * rootR (rep_line.comp hq)):=by
  obtain ⟨Y,ty,my,f,hf,hi,p,A,h⟩:=hp.cleave
  apply inj_eact (hf:=hf) hi
  have eq:=congrArg (eact hf) hz
  rw [map_pow,rootR_act,map_zero] at eq
  rw [map_sub,map_nsmul,map_mul,rootR_act,← Bdl.s_pull,← Bdl.s_pull,← Bdl.s_pull,
    h.sum (hp.pull hf),h.sum (hp.pull hf)]
  refine (twistOp_cleave e (hp.pull hf) (hq.comp hf) h _).trans ?_
  simp only [sq_sub_pow _ _ eq,Finset.sum_sub_distrib,Finset.sum_mul,Finset.smul_sum]
variable {A B: Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] [Nontrivial A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [FiniteDimensional ℂ B] [Nontrivial B]
def twoOp (e: W ≃L[ℂ] (U →L[ℂ] V)) (f: A ≃L[ℂ] W × W) (g: B ≃L[ℂ] A × A)
    (p₀: V →L[ℂ] V) (q₀: U →L[ℂ] U) (p: V →L[ℂ] V) (z: U →L[ℂ] U):=
  deltaOp g (deltaOp f (twistOp e p z) (twistOp e p₀ z))
    (deltaOp f (twistOp e p q₀) (twistOp e p₀ q₀))
lemma twoOp_bd (e: W ≃L[ℂ] (U →L[ℂ] V)) (f: A ≃L[ℂ] W × W) (g: B ≃L[ℂ] A × A)
    (hp: Bdl P (a+1)) (hq: Continuous q) (x: X)
    (hd: finrank ℂ W = a+1+(b+1)) (ht: finrank ℂ A = a+1+(b+1)+(d+1)):
    Bdl (fun y ↦ twoOp e f g (P x) (q x).val (P y) (q y).val) (a+1+(b+1)+(d+1)):=
  deltaOp_bd g
    (deltaOp_bd f (twistOp_bd e hp hq) (twistOp_bd e (hp.pull
      (continuous_const (X:=X) (y:=x))) hq) hd)
    (deltaOp_bd f (twistOp_bd e hp (continuous_const (y:=q x))) (twistOp_bd e
      (hp.pull (continuous_const (X:=X) (y:=x))) (continuous_const (y:=q x))) hd) ht
set_option maxHeartbeats 900000 in
lemma twoOp_s (e: W ≃L[ℂ] (U →L[ℂ] V)) (f: A ≃L[ℂ] W × W) (g: B ≃L[ℂ] A × A)
    (hp: Bdl P (a+1)) (hq: Continuous q) (x: X)
    (hd: finrank ℂ W = a+1+(b+1)) (ht: finrank ℂ A = a+1+(b+1)+(d+1))
    (hz: rootR (rep_line.comp hq)^2 = 0) (hk: 0 < k):
    (twoOp_bd e f g hp hq x hd ht).s (k+1) = -((k+1) • (hp.s k * rootR (rep_line.comp hq))):=by
  have hc: Bdl (fun _: X ↦ P x) (a+1):=hp.pull (continuous_const (y:=x))
  have hj: Continuous (fun _: X ↦ q x):=continuous_const
  have hy: rootR (rep_line.comp hj) = 0:=root_const (rep_ne (q x))
  have ht': rootR (rep_line.comp hj)^2 = 0:=by rw [hy]; simp
  have hk':=Nat.succ_pos k
  refine (deltaOp_s (a:=a+1+b) (b:=d) g (deltaOp_bd (b:=b+1) f (twistOp_bd e hp hq) (twistOp_bd e hc hq) hd)
    (deltaOp_bd (b:=b+1) f (twistOp_bd e hp hj) (twistOp_bd e hc hj) hd) ht hk').trans ?_
  rw [deltaOp_s _ _ _ hd hk',deltaOp_s _ _ _ hd hk',twistOp_s _ _ _ hz,twistOp_s _ _ _ hz,
    twistOp_s _ _ _ ht',twistOp_s _ _ _ ht',hc.s_const hk,hc.s_const hk',hy]
  simp
  all_goals first | assumption | exact twistOp_bd e hp hq | exact twistOp_bd e hp hj |
    exact twistOp_bd e hc hq | exact twistOp_bd e hc hj
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
section
variable {Z X: Type} [TopologicalSpace Z] [T2Space Z] [TopologicalSpace X] [T2Space X]
    {i: Z → X}
def crush (i: Z → X): X → OnePoint Z:=
  Function.extend i OnePoint.some (fun _ ↦ OnePoint.infty)
lemma crush_on (hi: Topology.IsOpenEmbedding i) (z: Z):
    crush i (i z) = z:=hi.injective.extend_apply _ _ _
lemma crush_off {x: X} (hx: x ∉ range i):
    crush i x = OnePoint.infty:=by
  unfold crush Function.extend
  exact dif_neg hx
lemma crush_cont (hi: Topology.IsOpenEmbedding i): Continuous (crush i):=by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx: x ∈ range i
  · obtain ⟨z,rfl⟩:=hx
    rw [← hi.continuousAt_iff]
    have he: crush i ∘ i = OnePoint.some:=funext (crush_on hi)
    rw [he]
    exact OnePoint.continuous_coe.continuousAt
  rw [ContinuousAt,crush_off hx,tendsto_def]
  intro s hs
  rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact,mem_sup,mem_map,
    mem_cocompact] at hs
  obtain ⟨⟨K,hK,h⟩,hs⟩:=hs
  refine mem_of_superset ((hK.image hi.continuous).isClosed.isOpen_compl.mem_nhds
    (show x ∉ i '' K from fun t ↦ hx (image_subset_range _ _ t))) ?_
  intro y hy
  change crush i y ∈ s
  by_cases e: y ∈ range i
  · obtain ⟨z,rfl⟩:=e
    rw [crush_on hi]
    exact h (show z ∉ K from fun hz ↦ hy ⟨z,hz,rfl⟩)
  rw [crush_off e]
  exact hs
def both (p: Z × X): OnePoint Z × OnePoint X:=(p.1,p.2)
lemma both_emb: Topology.IsOpenEmbedding (both (Z:=Z) (X:=X)):=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
lemma near_top {Y: Type} {P: OnePoint Z → Y}
    (h: ∀ᶠ z in 𝓝 OnePoint.infty,P z = P OnePoint.infty):
    ∃ K: Set Z,IsCompact K ∧ ∀ z ∉ K,P z = P OnePoint.infty:=by
  rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact] at h
  exact mem_cocompact.mp (mem_map.mp (mem_sup.mp h).1)
def spread {Y: Type} (F: OnePoint Z × OnePoint X → Y) (p: OnePoint (Z × X)): Y:=
  Option.elim (show Option (Z × X) from p) (F (OnePoint.infty,OnePoint.infty))
    (fun t ↦ F (both t))
lemma spread_crush [LocallyCompactSpace Z] [LocallyCompactSpace X] {Y: Type} {F: OnePoint Z × OnePoint X → Y}
    (h: ∀ z x,z = OnePoint.infty ∨ x = OnePoint.infty →
      F (z,x) = F (OnePoint.infty,OnePoint.infty)):
    spread F ∘ crush both = F:=by
  funext p
  by_cases hp: p ∈ range both
  · obtain ⟨z,rfl⟩:=hp
    rw [Function.comp_apply,crush_on both_emb]
    rfl
  rw [Function.comp_apply,crush_off hp]
  refine (h p.1 p.2 ?_).symm
  by_contra! e
  obtain ⟨z,hz⟩: p.1 ∈ range OnePoint.some:=by
    by_contra hn
    exact e.1 (show p.1 ∈ ({OnePoint.infty}: Set _) by
      rw [← OnePoint.compl_range_coe]; exact hn)
  obtain ⟨x,hx⟩: p.2 ∈ range OnePoint.some:=by
    by_contra hn
    exact e.2 (show p.2 ∈ ({OnePoint.infty}: Set _) by
      rw [← OnePoint.compl_range_coe]; exact hn)
  exact hp ⟨(z,x),Prod.ext hz hx⟩
lemma spread_near {Y: Type} {F: OnePoint Z × OnePoint X → Y}
    {K: Set Z} {L: Set X} (hK: IsCompact K) (hL: IsCompact L)
    (h: ∀ z x,z ∉ K ∨ x ∉ L → F (both (z,x)) = F (OnePoint.infty,OnePoint.infty)):
    ∀ᶠ p in 𝓝 OnePoint.infty,spread F p = spread F OnePoint.infty:=by
  rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact]
  refine mem_sup.mpr ⟨mem_map.mpr (mem_cocompact.mpr ⟨_,hK.prod hL,?_⟩),rfl⟩
  rintro ⟨z,x⟩ hp
  exact h z x (not_and_or.mp hp)
lemma spread_bd {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {F: OnePoint Z × OnePoint X → V →L[ℂ] V}
    {a: ℕ} (h: Bdl F a)
    (hn: ∀ᶠ p in 𝓝 OnePoint.infty,spread F p = spread F OnePoint.infty):
    Bdl (spread F) a:=by
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    induction p using OnePoint.rec with
    | infty => exact Filter.EventuallyEq.tendsto hn
    | coe z => exact OnePoint.continuousAt_coe.mpr (h.cont.comp both_emb.continuous).continuousAt
  · intro p
    induction p using OnePoint.rec with
    | infty => exact h.idem (OnePoint.infty,OnePoint.infty)
    | coe z => exact h.idem (both z)
  intro p
  induction p using OnePoint.rec with
  | infty => exact h.rk (OnePoint.infty,OnePoint.infty)
  | coe z => exact h.rk (both z)
end
abbrev Rvec (n: ℕ):=EuclideanSpace ℝ (Fin n)
abbrev Bvec (n: ℕ):=EuclideanSpace ℂ (Fin n)
section
variable {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {n: ℕ}
def polar (v: ↥(Metric.sphere (0: Rvec (n+1)) 1)):
    OnePoint (Rvec n) ≃ₜ ↥(Metric.sphere (0: Rvec (n+1)) 1):=by
  haveI: Fact (finrank ℝ (Rvec (n+1)) = n+1):=⟨by simp [Rvec]⟩
  let e:=(stereographic' n v).symm
  have hs: e.source = univ:=stereographic'_target v
  refine OnePoint.equivOfIsEmbeddingOfRangeEq v e (e.isOpenEmbedding hs).isEmbedding ?_
  rw [← image_univ,← hs,e.image_source_eq_target]
  exact stereographic'_source v
lemma point_metric (Z: Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]:
    TopologicalSpace.MetrizableSpace (OnePoint Z):=by
  let n:=finrank ℝ Z
  let e: Z ≃L[ℝ] Rvec n:=ContinuousLinearEquiv.ofFinrankEq (by simp [Rvec,n])
  obtain ⟨v,hv⟩:=(NormedSpace.sphere_nonempty (x:=(0:Rvec (n+1)))).mpr zero_le_one
  exact (e.toHomeomorph.onePointCongr.trans (polar ⟨v,hv⟩)).isEmbedding.metrizableSpace
structure Island {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (P: OnePoint Z → V →L[ℂ] V) (a: ℕ): Prop where
  bd: Bdl P a
  smooth: ContDiff ℝ ∞ (fun z: Z ↦ P z)
  far: ∀ᶠ z in 𝓝 OnePoint.infty,P z = P OnePoint.infty
end
section
variable {Z X: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)] [TopologicalSpace.MetrizableSpace (OnePoint X)]
    [TopologicalSpace.MetrizableSpace (OnePoint (Z × X))]
    {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {F: OnePoint Z × OnePoint X → V →L[ℂ] V}
lemma spread_nonzero {a k: ℕ} (h: Bdl F (a+1))
    (hn: ∀ᶠ p in 𝓝 OnePoint.infty,spread F p = spread F OnePoint.infty)
    (ht: ∀ z x,z = OnePoint.infty ∨ x = OnePoint.infty →
      F (z,x) = F (OnePoint.infty,OnePoint.infty))
    (hs: h.s k ≠ 0): (spread_bd h hn).s k ≠ 0:=by
  intro hz
  apply hs
  have h0:=(spread_bd h hn).s_pull (crush_cont both_emb) k
  rw [hz,map_zero] at h0
  have helper {G: OnePoint Z × OnePoint X → V →L[ℂ] V} (hg: Bdl G (a+1))
      (he: G = F) (hh: hg.s k = 0): h.s k = 0:=by subst G; exact hh
  exact helper _ (spread_crush ht) h0
lemma twoOp_zero {U W A B: Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    (e: W ≃L[ℂ] (U →L[ℂ] V)) (f: A ≃L[ℂ] W × W) (g: B ≃L[ℂ] A × A)
    {P: OnePoint Z → V →L[ℂ] V} {q: OnePoint X → CPt U} {a: ℕ}
    (hp: Bdl P a) (hq: Continuous q) {z: OnePoint Z} {x: OnePoint X}
    (h: P z = P OnePoint.infty ∨ q x = q OnePoint.infty):
    twoOp e f g (P OnePoint.infty) (q OnePoint.infty).val (P z) (q x).val =
    twoOp e f g (P OnePoint.infty) (q OnePoint.infty).val
      (P OnePoint.infty) (q OnePoint.infty).val:=by
  have ht:=twistOp_bd e (hp.pull (continuous_fst (Y:=OnePoint X))) (hq.comp continuous_snd)
  have hi (y: OnePoint X):=deltaOp_same f _ (ht.idem (OnePoint.infty,y))
  have hr:=ht.rk (z,x)
  have hm:=Submodule.finrank_le (twistOp e (P z) (q x).val).range
  change finrank ℂ (twistOp e (P z) (q x).val).range = a at hr
  have hj (u: OnePoint Z):=deltaOp_same g _ ((deltaOp_bd f
    (twistOp_bd e hp (continuous_const (y:=q OnePoint.infty)))
    (twistOp_bd e (hp.pull (continuous_const (X:=OnePoint Z) (y:=OnePoint.infty)))
      (continuous_const (y:=q OnePoint.infty))) (b:=finrank ℂ W-a)
        (by omega)).idem u)
  unfold twoOp
  rcases h with h|h
  · rw [h]
    exact congrArg (fun t ↦ deltaOp g t _) ((hi x).trans (hi OnePoint.infty).symm)
  rw [h]
  exact (hj z).trans (hj OnePoint.infty).symm
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module
abbrev Spin:=Bvec 2
structure CircleRay [TopologicalSpace.MetrizableSpace (OnePoint ℂ)]
    (q: OnePoint ℂ → CPt Spin): Prop where
  cont: Continuous q
  smooth: ContDiff ℝ ∞ (fun z: ℂ ↦ (q z).val)
  far: ∀ᶠ z in 𝓝 OnePoint.infty,q z = q OnePoint.infty
  top: ∃ e: OnePoint ℂ ≃ₜ CPt Spin,rootR (rep_line.comp cont) =
    rootR (rep_line.comp e.continuous)
variable [TopologicalSpace.MetrizableSpace (OnePoint ℂ)] {q: OnePoint ℂ → CPt Spin}
section
variable {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
lemma spin_pb (e: OnePoint ℂ ≃ₜ CPt Spin) (d: ℕ):
    PB d 1 (Arrow.all (continuous_fst (X:=X) (Y:=OnePoint ℂ)))
      (incE _ (rootR (rep_line.comp (e.continuous.comp continuous_snd)))):=by
  let f:=(Homeomorph.refl X).prodCongr e
  have hf: Arrow univ (univ ×ˢ univ) f:=
    ⟨isOpen_univ,f.continuous.continuousOn,fun _ _ ↦ ⟨trivial,trivial⟩⟩
  have hg: Arrow (univ ×ˢ univ) univ f.symm:=
    ⟨isOpen_univ.prod isOpen_univ,f.symm.continuous.continuousOn,mapsTo_univ _ _⟩
  have hb: Bijective (act hf):=
    act_equiv hf hg (fun p _ ↦ f.symm_apply_apply p) (fun p _ ↦ f.apply_symm_apply p)
  have h:=PB.change _ (Arrow.all continuous_fst) hf hb (fun _ _ ↦ rfl)
    (ray_basis isOpen_univ (show finrank ℂ Spin = 1+1 from bdim _) d)
  have he: incE _ (rootR (rep_line.comp (e.continuous.comp
      (continuous_snd (X:=X))))) = act hf (curl (univ ×ˢ univ) kernelR):=by
    rw [← rootR_act rep_line (e.continuous.comp continuous_snd),incE_act]
    change act (Arrow.all (e.continuous.comp continuous_snd)) (curl univ angleR) = _
    rw [act_curl angleR_flat,act_curl (angleR_flat.act (secondH isOpen_univ isOpen_univ))]
    rfl
  rw [he]
  exact h
lemma CircleRay.mul_ne (h: CircleRay q) {a: EH X} {k: ℕ}
    (ha: pureH k (incE _ a)) (hn: a ≠ 0):
    eact (continuous_fst (Y:=OnePoint ℂ)) a *
      rootR (rep_line.comp (h.cont.comp continuous_snd)) ≠ 0:=by
  obtain ⟨e,he⟩:=h.top
  change _ * rootR ((rep_line.comp h.cont).comp continuous_snd) ≠ _
  rw [← rootR_act (rep_line.comp h.cont) continuous_snd,he,rootR_act]
  intro h0
  apply hn
  apply incE_inj
  rw [map_zero]
  apply (spin_pb e (k+2*1)).inject (le_refl 1) ha le_rfl
  rw [pow_one,← incE_act,← map_mul]
  exact (congrArg (incE _) h0).trans (map_zero _)
end
section
variable {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)]
    [TopologicalSpace.MetrizableSpace (OnePoint (Z × ℂ))]
    {V W A B: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    {P: OnePoint Z → V →L[ℂ] V} {a b d k: ℕ}
lemma Island.grow (h: Island P (a+1)) (l: CircleRay q)
    (e: W ≃L[ℂ] (Spin →L[ℂ] V)) (f: A ≃L[ℂ] W × W) (g: B ≃L[ℂ] A × A)
    (hd: finrank ℂ W = a+1+(b+1)) (ht: finrank ℂ A = a+1+(b+1)+(d+1))
    (hk: 0 < k) (hs: h.bd.s k ≠ 0):
    ∃ Q: OnePoint (Z × ℂ) → B →L[ℂ] B,∃ t: Island Q (a+1+(b+1)+(d+1)),
      t.bd.s (k+1) ≠ 0:=by
  let r: OnePoint Z × OnePoint ℂ:=(OnePoint.infty,OnePoint.infty)
  let F (p: OnePoint Z × OnePoint ℂ):=
    twoOp e f g (P r.1) (q r.2).val (P p.1) (q p.2).val
  have hp:=h.bd.pull (continuous_fst (Y:=OnePoint ℂ))
  have hq:=l.cont.comp (continuous_snd (X:=OnePoint Z))
  have hb: Bdl F (a+1+(b+1)+(d+1)):=twoOp_bd e f g hp hq r hd ht
  have hn: ∀ᶠ p in 𝓝 OnePoint.infty,spread F p = spread F OnePoint.infty:=by
    obtain ⟨K,hK,hk⟩:=near_top h.far
    obtain ⟨L,hL,hl⟩:=near_top l.far
    exact spread_near hK hL fun z x hx ↦ twoOp_zero e f g h.bd l.cont
      (hx.imp (hk z) (hl x))
  have sm: ContDiff ℝ ∞ (fun z: Z × ℂ ↦ spread F z):=by
    have h1:=h.smooth.comp (contDiff_fst (F:=ℂ))
    have h2:=l.smooth.comp (contDiff_snd (E:=Z))
    exact deltaOp_sm g (deltaOp_sm f (twistOp_sm e h1 h2) (twistOp_sm e contDiff_const h2))
      (deltaOp_sm f (twistOp_sm e h1 contDiff_const) (twistOp_sm e contDiff_const contDiff_const))
  refine ⟨_,⟨spread_bd hb hn,sm,hn⟩,spread_nonzero hb hn ?_ ?_⟩
  · exact fun z x hx ↦ twoOp_zero e f g h.bd l.cont
      (hx.imp (congrArg P) (congrArg q))
  have hz: rootR (rep_line.comp hq)^2 = 0:=by
    rw [← rootR_act rep_line hq,← map_pow,root_nil (show finrank ℂ Spin = 2 from bdim _),
      map_zero]
  rw [twoOp_s e f g hp hq r hd ht hz hk,neg_ne_zero,← Nat.cast_smul_eq_nsmul ℝ]
  rw [h.bd.s_pull continuous_fst]
  exact smul_ne_zero (by positivity) (l.mul_ne (h.bd.s_pure k) hs)
end
lemma CircleRay.nonzero (l: CircleRay q): rootR (rep_line.comp l.cont) ≠ 0:=by
  intro hz
  have h: (1: EH Unit) ≠ 0:=fun e ↦ class_unit_ne () (by
    simpa using congrArg (incE Unit) e)
  have hh:=l.mul_ne (a:=(1:EH Unit)) (k:=0) (by rw [map_one]; exact pure_one _) h
  apply hh
  change _ * rootR ((rep_line.comp l.cont).comp continuous_snd) = 0
  rw [← rootR_act (rep_line.comp l.cont) continuous_snd,hz,map_zero,mul_zero]
def Beach (Z: Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)] (k: ℕ): Prop:=
  ∃ m a: ℕ,∃ P: OnePoint Z → Bvec (m+1) →L[ℂ] Bvec (m+1),
    ∃ h: Island P (a+1),h.bd.s k ≠ 0
lemma CircleRay.start (l: CircleRay q): Beach ℂ 1:=by
  let P x:=(q x).val
  have hb: Bdl P (0+1):=cp_bd.pull l.cont
  refine ⟨1,0,P,⟨hb,l.smooth,l.far.mono fun x hx ↦ congrArg Subtype.val hx⟩,?_⟩
  have he: hb.s 1 = rootR (rep_line.comp l.cont):=by
    rw [hb.s_lines (Fintype.card_fin _) (fun _ ↦ rep_line.comp l.cont)
      (T:=fun _ _ ↦ ContinuousLinearMap.id ℂ Spin) (fun _ ↦ continuous_const)]
    · simp
    · intro i x v hv
      exact ⟨_,hv.symm.trans (rep_apply _ _)⟩
    exact fun _ _ _ hh ↦ hh 0
  rw [he]
  exact l.nonzero
lemma CircleRay.step {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)]
    [TopologicalSpace.MetrizableSpace (OnePoint (Z × ℂ))]
    (l: CircleRay q) {k: ℕ} (hk: 0 < k) (h: Beach Z k): Beach (Z × ℂ) (k+1):=by
  obtain ⟨m,a,P,h,hs⟩:=h
  let n:=2*m+1
  let W:=Bvec (n+1)
  let A:=Bvec (2*n+1+1)
  let B:=Bvec (4*n+3+1)
  have hw: finrank ℂ W = n+1:=bdim _
  have ha: finrank ℂ A = 2*n+1+1:=bdim _
  have hb: finrank ℂ B = 4*n+3+1:=bdim _
  let e: W ≃L[ℂ] (Spin →L[ℂ] Bvec (m+1)):=ContinuousLinearEquiv.ofFinrankEq (by
    rw [hw,← (LinearMap.toContinuousLinearMap (𝕜:=ℂ) (E:=Spin) (F':=Bvec (m+1))).finrank_eq,
      finrank_linearMap]
    simp [Spin,Bvec,n]
    <;> omega)
  let f: A ≃L[ℂ] W × W:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [ha,finrank_prod,hw]; omega)
  let g: B ≃L[ℂ] A × A:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [hb,finrank_prod,ha]; omega)
  have ht:=Submodule.finrank_le (P OnePoint.infty).range
  rw [h.bd.rk,show finrank ℂ (Bvec (m+1)) = m+1 from bdim _] at ht
  obtain ⟨Q,t,hn⟩:=h.grow (b:=n-(a+1)) (d:=n) l e f g (by unfold n at *; omega)
    (by unfold n at *; omega) hk hs
  exact ⟨_,_,Q,t,hn⟩
lemma CircleRay.island (l: CircleRay q) (k: ℕ):
    ∃ (Z: Type) (_: NormedAddCommGroup Z) (_: NormedSpace ℝ Z) (_: FiniteDimensional ℝ Z)
      (_: TopologicalSpace.MetrizableSpace (OnePoint Z)),
      finrank ℝ Z = 2*(k+1) ∧ Beach Z (k+1):=by
  induction k with
  | zero => exact ⟨ℂ,inferInstance,inferInstance,inferInstance,inferInstance,
      Complex.finrank_real_complex,l.start⟩
  | succ k ih =>
    obtain ⟨Z,t,m,d,w,hz,h⟩:=ih
    letI:=point_metric (Z × ℂ)
    exact ⟨Z × ℂ,inferInstance,inferInstance,inferInstance,inferInstance,by
      rw [finrank_prod,hz,Complex.finrank_real_complex]; omega,l.step (Nat.succ_pos k) h⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open InnerProductSpace Module
variable (e: (ℂ × ℂ) ≃L[ℂ] Spin)
def diskB: ContDiffBump (0: ℂ):=⟨1,2,by norm_num,by norm_num⟩
def hopV (z: ℂ) (t: ℝ):=e (1 - (t:ℂ) + t * (diskB z: ℂ),z)
lemma hop_ne (z: ℂ) (t: ℝ): hopV e z t ≠ 0:=by
  rw [hopV,map_ne_zero_iff _ e.injective]
  intro h
  have hz: z = 0:=congrArg Prod.snd h
  have hm: diskB 0 = 1:=diskB.one_of_mem_closedBall (by simp [diskB])
  simpa [hz,hm] using congrArg Prod.fst h
def hop (x: OnePoint ℂ) (t: ℝ): CPt Spin:=
  Option.elim (show Option ℂ from x) (ray (e (0,1))) (fun z ↦ ray (hopV e z t))
def invH (x: OnePoint ℂ): ℂ:=Option.elim (show Option ℂ from x) 0 Inv.inv
lemma hop_far: ∀ᶠ x in 𝓝 OnePoint.infty,∀ u,hop e x u =
    ray (e ((1-(u:ℂ))*invH x,1)):=by
  rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact]
  refine mem_sup.mpr ⟨mem_map.mpr (mem_cocompact.mpr
    ⟨_,isCompact_closedBall 0 (2:ℝ),?_⟩),?_⟩
  · intro z hz u
    have h: 2 < dist z 0:=lt_of_not_ge hz
    have hn: z ≠ 0:=by intro e; norm_num [e] at h
    change ray (hopV e z u) = ray (e ((1-(u:ℂ))*z⁻¹,1))
    rw [← ray_smul (inv_ne_zero hn) (hop_ne e z u),hopV,← map_smul]
    simp [diskB.zero_of_le_dist (show diskB.rOut ≤ dist z 0 from h.le),
      Prod.smul_mk,hn,mul_comm]
  · intro u
    change ray (e (0,1)) = ray (e ((1-(u:ℂ))*0,1))
    rw [mul_zero]
lemma hop_cont: Continuous (fun p: OnePoint ℂ × ℝ ↦ hop e p.1 p.2):=by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  induction x using OnePoint.rec with
  | coe z =>
    let i: ℂ × ℝ → OnePoint ℂ × ℝ:=Prod.map OnePoint.some id
    have hi: Topology.IsOpenEmbedding i:=
      OnePoint.isOpenEmbedding_coe.prodMap .id
    change ContinuousAt _ (i (z,t))
    rw [← hi.continuousAt_iff]
    have hc: Continuous (fun p: ℂ × ℝ ↦ hopV e p.1 p.2):=by
      unfold hopV
      have hb: Continuous (fun p: ℂ × ℝ ↦ diskB p.1):=diskB.continuous.comp continuous_fst
      fun_prop
    exact (ray_cont (hop_ne e z t)).comp (f:=fun p: ℂ × ℝ ↦ hopV e p.1 p.2) (hc.continuousAt (x:=(z,t)))
  | infty =>
    have hi: ContinuousAt invH OnePoint.infty:=by
      rw [OnePoint.continuousAt_infty',coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hv: ContinuousAt (fun p: OnePoint ℂ × ℝ ↦
        e ((1-(p.2:ℂ))*invH p.1,1)) (OnePoint.infty,t):=
      by
        have he: ContinuousAt (fun p: OnePoint ℂ × ℝ ↦ invH p.1) (OnePoint.infty,t):=
          ContinuousAt.comp (g:=invH) (f:=Prod.fst) (x:=(OnePoint.infty,t)) hi continuous_fst.continuousAt
        fun_prop
    have hn: e ((1-(t:ℂ))*invH OnePoint.infty,1) ≠ 0:=by
      rw [map_ne_zero_iff _ e.injective]; simp
    refine ((ray_cont hn).comp (f:=fun p: OnePoint ℂ × ℝ ↦ e ((1-(p.2:ℂ))*invH p.1,1)) hv).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (hop_far e)] with p hp using (hp p.2).symm
lemma hop_zero (z: ℂ): hop e z 0 = ray (e (1,z)):=by
  change ray (hopV e z 0) = _
  simp [hopV]
lemma hop_bij: Bijective (fun x ↦ hop e x 0):=by
  let v (x: OnePoint ℂ):=Option.elim (show Option ℂ from x) ((0,1): ℂ × ℂ) (fun z ↦ (1,z))
  have he (x): hop e x 0 = ray (e (v x)):=by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact hop_zero e z
  have hn (x): e (v x) ≠ 0:=by
    rw [map_ne_zero_iff _ e.injective]
    induction x using OnePoint.rec with
    | infty => exact fun h ↦ one_ne_zero (congrArg Prod.snd h: (1:ℂ) = 0)
    | coe z => exact fun h ↦ one_ne_zero (congrArg Prod.fst h: (1:ℂ) = 0)
  constructor
  · intro x y h
    change hop e x 0 = hop e y 0 at h
    rw [he,he] at h
    have ht: scalarR (e (v x)) • v y = scalarR (e (v y)) • v x:=by
      apply e.injective
      rw [map_smul,map_smul,← scalarR_eq (hn y),← scalarR_eq (hn x)]
      simp only [scalarR_eq (hn y),scalarR_eq (hn x)]
      exact by
        calc
          _ = scalarR (e (v x)) • (scalarR (e (v y)) • rep (ray (e (v y)))):=
            congrArg (_ • ·) (scalarR_eq (hn y)).symm
          _ = _:=by rw [smul_comm,← h,scalarR_eq (hn x)]
    generalize ha: scalarR (e (v x)) = a at ht
    generalize hb: scalarR (e (v y)) = b at ht
    have han:=ha ▸ scalarR_ne (hn x)
    have hbn:=hb ▸ scalarR_ne (hn y)
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · rfl
    · exact (han (by have h: a * 1 = b * 0:=congrArg Prod.fst ht; simpa using h)).elim
    · exact (hbn (by have h: b * 1 = a * 0:=(congrArg Prod.fst ht).symm; simpa using h)).elim
    · rename_i x y
      change a • ((1,y): ℂ × ℂ) = b • (1,x) at ht
      have hab: a = b:=by simpa using congrArg Prod.fst ht
      rw [← hab] at ht
      exact congrArg OnePoint.some (mul_left_cancel₀ han (congrArg Prod.snd ht: a*y=a*x)).symm
  intro p
  obtain ⟨⟨u,z⟩,hz⟩:=e.surjective (rep p)
  by_cases hu: u = 0
  · subst u
    have hn: z ≠ 0:=by intro h; subst z; exact rep_ne p (hz.symm.trans (map_zero e))
    refine ⟨OnePoint.infty,?_⟩
    change ray (e (0,1)) = p
    rw [← ray_rep p,← ray_smul (inv_ne_zero hn) (rep_ne p),← hz,← map_smul]
    simp [Prod.smul_mk,hn]
  refine ⟨u⁻¹*z,?_⟩
  change hop e _ 0 = p
  rw [hop_zero,← ray_rep p,← ray_smul (inv_ne_zero hu) (rep_ne p),← hz,← map_smul]
  simp [Prod.smul_mk,hu]
lemma hop_sm {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v: V} (hv: v ≠ 0): ContDiffAt ℝ ∞ rproj v:=by
  let L: V →L[ℝ] V →L[ℂ] ℂ:=
    { toFun:=innerSL ℂ
      map_add':=map_add _
      map_smul':=by
        intro c w
        ext u
        change inner ℂ (c • w) u = c • inner ℂ w u
        rw [← Complex.coe_smul]
        exact inner_smul_real_left w u c
      cont:=(innerSL ℂ).continuous }
  have a: ContDiffAt ℝ ∞ (fun x: V ↦ (inner ℂ x x)⁻¹) v:=
    (contDiffAt_id.inner ℂ contDiffAt_id).inv (inner_self_ne_zero.mpr hv)
  let B: (V →L[ℂ] ℂ) →L[ℂ] V →L[ℂ] V →L[ℂ] V:=ContinuousLinearMap.smulRightL ℂ V V
  have ht: ContDiff ℂ ∞ B:=ContinuousLinearMap.contDiff (𝕜:=ℂ)
    (F:=V →L[ℂ] V →L[ℂ] V) B
  have h:=(ht.restrict_scalars ℝ).contDiffAt.comp v L.contDiff.contDiffAt
  have k0: ContDiff ℂ ∞ (fun p: (V →L[ℂ] V →L[ℂ] V) × V ↦ p.1 p.2):=
    contDiff_fst.clm_apply contDiff_snd
  have k:=(k0.restrict_scalars ℝ).contDiffAt.comp v (h.prodMk (contDiffAt_id (x:=v)))
  exact a.smul k
lemma hop_smooth: ContDiff ℝ ∞ (fun z: ℂ ↦ (hop e z 1).val):=by
  have hb: ContDiff ℝ ∞ (fun z ↦ diskB z):=diskB.contDiff
  have hv: ContDiff ℝ ∞ (fun z ↦ hopV e z 1):=by
    unfold hopV
    refine ((e.toContinuousLinearMap.restrictScalars ℝ).contDiff).comp ?_
    have hh: ContDiff ℝ ∞ (fun z ↦ (diskB z:ℂ)):=
      Complex.ofRealCLM.contDiff.comp hb
    exact (contDiff_const.add (contDiff_const.mul hh)).prodMk contDiff_id
  rw [show (fun z: ℂ ↦ (hop e z 1).val) = rproj ∘ (fun z ↦ hopV e z 1) from
    funext (fun z ↦ ray_val (hop_ne e z 1))]
  exact contDiff_iff_contDiffAt.mpr fun z ↦ (hop_sm (hop_ne e z 1)).comp z hv.contDiffAt
lemma circle_ray [TopologicalSpace.MetrizableSpace (OnePoint ℂ)]:
    ∃ q: OnePoint ℂ → CPt Spin,CircleRay q:=by
  let d: (ℂ × ℂ) ≃L[ℂ] Spin:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod,finrank_self,show finrank ℂ Spin = 2 from bdim _])
  have hc (t: ℝ): Continuous (fun z ↦ hop d z t):=
    (hop_cont d).comp (continuous_id.prodMk continuous_const)
  refine ⟨_,hc 1,hop_smooth d,?_,?_⟩
  · filter_upwards [hop_far d] with z hz
    rw [hz]
    change _ = ray (d (0,1))
    simp
  let g:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ (hop_bij d)) (hc 0)
  refine ⟨g,?_⟩
  rw [← rootR_act rep_line (hc 1),← rootR_act rep_line g.continuous]
  apply incE_inj
  rw [incE_act,incE_act]
  exact (act_hom (Arrow.all g.continuous) (Arrow.all (hc 1))
    (fun p ↦ hop d p.1 p.2) (hop_cont d).continuousOn (fun _ _ _ ↦ trivial)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).symm
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma measure_image_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {s: Set (Fin d → ℝ)} {f: (Fin d → ℝ) → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  let projL: (Fin D → ℝ) →ₗ[ℝ] (Fin d → ℝ):=
    { toFun:=fun v i => v ⟨i.1,Nat.lt_trans i.2 hdD⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
  let proj: (Fin D → ℝ) →L[ℝ] (Fin d → ℝ):=projL.toContinuousLinearMap
  let F: (Fin D → ℝ) → (Fin D → ℝ):=fun v => f (proj v)
  let S: Set (Fin D → ℝ):=proj ⁻¹' s
  have hImg: f '' s = F '' S:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let v: Fin D → ℝ:=fun k => if hk: k.1 < d then x ⟨k.1,hk⟩ else 0
      have hpv: proj v = x:=by
        ext i
        change (if hk: i.1 < d then x ⟨i.1,hk⟩ else 0) = x i
        simp [i.2]
      exact ⟨v,by simpa [S,hpv] using hx,by simp [F,hpv]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨proj v,hv,rfl⟩
  rw [hImg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f':=fun v => (fderiv ℝ f (proj v)).comp proj)
    (fun v hv => ((hf (proj v) hv).hasFDerivAt.comp v proj.hasFDerivAt).hasFDerivWithinAt)
    (fun v _ => ?_)
  let e: Fin D → ℝ:=Pi.single (M:=fun _: Fin D => ℝ) ⟨d,hdD⟩ (1: ℝ)
  have hpe: proj e = 0:=by
    ext i
    change Pi.single (M:=fun _: Fin D => ℝ) (⟨d,hdD⟩: Fin D) (1: ℝ) ⟨i.1,Nat.lt_trans i.2 hdD⟩ = 0
    have hne: (⟨i.1,Nat.lt_trans i.2 hdD⟩: Fin D) ≠ ⟨d,hdD⟩:=by
      intro h
      have:=congrArg Fin.val h
      exact Nat.ne_of_lt i.2 this
    simp [Pi.single_eq_of_ne hne]
  have hker: ((fderiv ℝ f (proj v)).comp proj) e = 0:=by
    simp [hpe]
  change LinearMap.det (((fderiv ℝ f (proj v)).comp proj).toLinearMap) = 0
  rw [← LinearMap.det_toMatrix' (((fderiv ℝ f (proj v)).comp proj).toLinearMap)]
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨d,hdD⟩ fun i => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hker i
lemma measure_image_prod_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {V: Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e: V ≃L[ℝ] (Fin d → ℝ))
    {s: Set V} {f: V → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  have hImg: f '' s = (f ∘ e.symm) '' (e '' s):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
    · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,by simp⟩
  rw [hImg]
  refine measure_image_eq_zero_of_lt hdD fun u hu => ?_
  rcases hu with ⟨x,hx,rfl⟩
  have h1: DifferentiableAt ℝ f (e.symm (e x)):=by simpa using hf x hx
  exact h1.comp (e x) e.symm.differentiableAt
section
variable {ι: Type} [Countable ι] {r R: ℕ}
variable {P: Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
lemma low_image {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (h: Module.finrank ℝ V < r) {s: Set V} {f: V → E r}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x): volume (f '' s) = 0:=by
  obtain ⟨e⟩: Nonempty (V ≃L[ℝ] E (Module.finrank ℝ V)):=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [E])
  exact measure_image_prod_eq_zero_of_lt h e hf
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MeasureTheory Module
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
lemma ker_nearby {A B: V →L[ℂ] V}
    (he: finrank ℂ A.range = finrank ℂ B.range) (hB: ∀ v,B (B v) = B v)
    (h: ‖B - A‖ < 1) {v: V} (hv: B v = 0):
    ∃ w: A.ker,w.val - B w.val = v:=by
  let L: A.ker →ₗ[ℂ] V:=(LinearMap.id - B.toLinearMap).comp A.ker.subtype
  have hi: Injective L:=by
    refine (injective_iff_map_eq_zero L).2 ?_
    intro w hw
    have hz: B w.val = w.val:=(sub_eq_zero.mp (show w.val - B w.val = 0 from hw)).symm
    have ha: A w.val = 0:=w.property
    have heq: (B - A) w.val = w.val:=by simp [hz,ha]
    have hl:=(B - A).le_opNorm w.val
    rw [heq] at hl
    by_contra hh
    have hn: w.val ≠ 0:=fun hh' ↦ hh (Subtype.ext hh')
    exact hl.not_gt (by simpa using mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn))
  have hr: L.range = B.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w,rfl⟩
      change B (w.val - B w.val) = 0
      rw [map_sub,hB,sub_self]
    · rw [LinearMap.finrank_range_of_inj hi]
      have h1:=A.toLinearMap.finrank_range_add_finrank_ker
      have h2:=B.toLinearMap.finrank_range_add_finrank_ker
      exact Nat.add_left_cancel (by rw [← h1,he] at h2; exact h2.symm:
        finrank ℂ B.range + finrank ℂ A.ker = finrank ℂ B.range + finrank ℂ B.ker)
  have hmem: v ∈ L.range:=by rw [hr]; exact hv
  exact hmem
def cutLine (A: V →L[ℂ] V) (v: V): V →L[ℂ] V:=
  A - (inner ℂ v v)⁻¹ • ((innerSL ℂ v).comp A).smulRight v
lemma cutLine_apply (A: V →L[ℂ] V) (v w: V):
    cutLine A v w = A w - ((inner ℂ v v)⁻¹ * inner ℂ v (A w)) • v:=by
  simp [cutLine,smul_smul]
lemma cutLine_range {A: V →L[ℂ] V} {v: V} (hA: ∀ w,A (A w) = A w)
    (hv: A v = v) (hn: v ≠ 0) (w: V):
    A (cutLine A v w) = cutLine A v w ∧ inner ℂ v (cutLine A v w) = 0:=by
  rw [cutLine_apply]
  constructor
  · rw [map_sub,map_smul,hA,hv]
  · rw [inner_sub_right,inner_smul_right,mul_comm _ (inner ℂ v v),
      mul_inv_cancel_left₀ (inner_self_ne_zero.2 hn),sub_self]
lemma cutLine_idem {A: V →L[ℂ] V} {v: V} (hA: ∀ w,A (A w) = A w)
    (hv: A v = v) (hn: v ≠ 0) (w: V):
    cutLine A v (cutLine A v w) = cutLine A v w:=by
  obtain ⟨h1,h2⟩:=cutLine_range hA hv hn w
  rw [cutLine_apply A v (cutLine A v w),h1,h2,mul_zero,zero_smul,sub_zero]
lemma cutLine_split {A: V →L[ℂ] V} {v: V} (hA: ∀ w,A (A w) = A w)
    (hv: A v = v) (hn: v ≠ 0):
    A.range = (cutLine A v).range ⊔ ℂ ∙ v ∧ Disjoint (cutLine A v).range (ℂ ∙ v):=by
  constructor
  · apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact Submodule.mem_sup.2 ⟨_,⟨w,rfl⟩,_,Submodule.mem_span_singleton.2
        ⟨(inner ℂ v v)⁻¹ * inner ℂ v (A w),rfl⟩,by
          change cutLine A v w + _ = A w
          rw [cutLine_apply,sub_add_cancel]⟩
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨v,hv⟩)
      rintro _ ⟨w,rfl⟩
      exact ⟨_,(cutLine_range hA hv hn w).1⟩
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨u,rfl⟩:=hw
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.1 hw'
    have hs:=(cutLine_range hA hv hn u).2
    change a • v = cutLine A v u at ha
    rw [← ha,inner_smul_right] at hs
    have h0:=(mul_eq_zero.mp hs).resolve_right (inner_self_ne_zero.2 hn)
    exact ha.symm.trans (by rw [h0,zero_smul])
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open MeasureTheory Module
variable {Z V: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)] [Nontrivial Z]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {P: OnePoint Z → V →L[ℂ] V} {a b k: ℕ}
lemma Island.finite (h: Island P a) (p: OnePoint Z): ∃ z: Z,P z = P p:=by
  induction p using OnePoint.rec with
  | coe z => exact ⟨z,rfl⟩
  | infty =>
    obtain ⟨s,hs,hso,hm⟩:=mem_nhds_iff.mp h.far
    obtain ⟨z,hz⟩:=OnePoint.denseRange_coe.exists_mem_open hso ⟨_,hm⟩
    exact ⟨z,hs hz⟩
lemma Island.bad (h: Island P a) (hd: finrank ℝ Z < 2*a)
    (e: V ≃L[ℝ] E (finrank ℝ V)) (p: OnePoint Z):
    volume (⋃ x ∈ {y | ‖P y - P p‖ < 1},e '' {v | P x v = 0}) = 0:=by
  let K:=(P p).ker
  let: FiniteDimensional ℝ K:=FiniteDimensional.trans ℝ ℂ K
  have hdim: finrank ℝ (Z × K) < finrank ℝ V:=by
    rw [finrank_prod,← finrank_mul_finrank ℝ ℂ K,← finrank_mul_finrank ℝ ℂ V,
      Complex.finrank_real_complex]
    have h':=(P p).toLinearMap.finrank_range_add_finrank_ker
    rw [h.bd.rk p] at h'
    change a + finrank ℂ K = _ at h'
    omega
  let F (z: Z × K):=e (z.2.val - P z.1 z.2.val)
  have hf: ∀ z ∈ univ,DifferentiableAt ℝ F z:=by
    intro z _
    let R:=ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
    have hu:=(R.contDiff.comp h.smooth).differentiable (by simp)
    have hL:=(K.subtypeL.restrictScalars ℝ).differentiableAt.comp z
      (show DifferentiableAt ℝ (@Prod.snd Z K) z from differentiableAt_snd)
    exact e.differentiableAt.comp z
      (hL.sub (((hu z.1).comp z (show DifferentiableAt ℝ (@Prod.fst Z K) z from
        differentiableAt_fst)).clm_apply hL))
  apply measure_mono_null _ (low_image hdim hf)
  intro z hz
  obtain ⟨x,hz'⟩:=mem_iUnion.1 hz
  obtain ⟨hn,v,hv,rfl⟩:=mem_iUnion.1 hz'
  obtain ⟨w,hw⟩:=ker_nearby ((h.bd.rk p).trans (h.bd.rk x).symm) (h.bd.idem x) hn hv
  obtain ⟨t,ht⟩:=h.finite x
  exact ⟨(t,w),trivial,by simp only [F,ht,hw]⟩
theorem Island.section' (hp: Island P a) (hd: finrank ℝ Z < 2*a):
    ∃ v,∀ x,P x v ≠ 0:=by
  let: FiniteDimensional ℝ V:=FiniteDimensional.trans ℝ ℂ V
  let e: V ≃L[ℝ] E (finrank ℝ V):=ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let U (p: OnePoint Z):={y | ‖P y - P p‖ < 1}
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover U
    (fun p ↦ isOpen_lt ((hp.bd.cont.sub continuous_const).norm) continuous_const)
    (fun p _ ↦ mem_iUnion.2 ⟨p,by simp [U]⟩)
  let bad (p: OnePoint Z):=⋃ x ∈ U p,e '' {v | P x v = 0}
  have hbad: volume (⋃ p: ↥s,bad p.val) = 0:=
    measure_iUnion_null fun p ↦ hp.bad hd e p.val
  by_contra! hc
  have he: (⋃ p: ↥s,bad p.val) = univ:=by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x,hx⟩:=hc (e.symm z)
    obtain ⟨p,hp⟩:=mem_iUnion.1 (hs (mem_univ x))
    obtain ⟨hs',hu⟩:=mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨⟨p,hs'⟩,mem_iUnion.2 ⟨x,mem_iUnion.2
      ⟨hu,e.symm z,hx,e.apply_symm_apply z⟩⟩⟩
  rw [he] at hbad
  exact isOpen_univ.measure_ne_zero volume univ_nonempty hbad
lemma cut_comp (p: V →L[ℂ] V) (v: V):
    cutLine p v = p - rproj v ∘L p:=by
  ext1 w
  rw [cutLine_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,rproj_apply]
  simp [rat,div_eq_mul_inv,mul_comm]
lemma Island.cut (h: Island P (a+1)) {v: V} (hv: ∀ x,P x v ≠ 0):
    Island (fun x ↦ cutLine (P x) (P x v)) a:=by
  have hs: ContDiff ℝ ∞ (fun z: Z ↦ P z v):=
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h.smooth).clm_apply
      contDiff_const
  have ht:=h.bd.cont.clm_apply (continuous_const (y:=v))
  refine ⟨⟨?_,fun x ↦ cutLine_idem (h.bd.idem x) (h.bd.idem x v) (hv x),?_⟩,?_,?_⟩
  · simp_rw [cut_comp]
    have hr: Continuous (rproj ∘ fun x ↦ P x v):=continuous_iff_continuousAt.2 fun x ↦
      ContinuousAt.comp (f:=fun t ↦ P t v) (x:=x) (rproj_cont (hv x)) ht.continuousAt
    exact h.bd.cont.sub (hr.clm_comp h.bd.cont)
  · intro x
    obtain ⟨he,hd⟩:=cutLine_split (h.bd.idem x) (h.bd.idem x v) (hv x)
    have he':=Submodule.finrank_sup_add_finrank_inf_eq
      (cutLine (P x) (P x v)).range (ℂ ∙ (P x v))
    rw [← he,h.bd.rk x,hd.eq_bot,finrank_span_singleton (hv x),finrank_bot,add_zero] at he'
    exact (Nat.succ.inj he').symm
  · simp_rw [cut_comp]
    have hr: ContDiff ℝ ∞ (fun z: Z ↦ rproj (P z v)):=
      contDiff_iff_contDiffAt.2 fun z ↦ ContDiffAt.comp (f:=fun t: Z ↦ P t v) (g:=rproj) z (hop_sm (hv z)) hs.contDiffAt
    exact h.smooth.sub (difOp hr h.smooth)
  exact h.far.mono fun x hx ↦ by rw [hx]
lemma cid_bd {X: Type} [TopologicalSpace X] {m: ℕ} (hd: finrank ℂ V = m):
    Bdl (fun _: X ↦ ContinuousLinearMap.id ℂ V) m:=
  ⟨continuous_const,fun _ _ ↦ rfl,fun _ ↦ by
    change finrank ℂ (LinearMap.id (R:=ℂ) (M:=V)).range = m
    rw [LinearMap.range_id,finrank_top,hd]⟩
lemma Island.cut_s (h: Island P (a+1+1)) {v: V} (hv: ∀ x,P x v ≠ 0)
    (hk: 0 < k): (h.cut hv).bd.s k = h.bd.s k:=by
  have hi:=cid_bd (X:=OnePoint Z) (show finrank ℂ ℂ = 0+1 from finrank_self ℂ)
  let g:=(h.cut hv).bd
  let T x:=cutLine (P x) (P x v)
  let S x:=innerSL ℂ (P x v)
  have hs: Continuous S:=(innerSL ℂ).continuous.comp
    (h.bd.cont.clm_apply continuous_const)
  have he:=g.whitney hi h.bd rfl (T:=T) (S:=S) g.cont hs
    (fun x z _ ↦ g.idem x z) (fun _ _ _ ↦ rfl) (by
      intro x z hz ht hu
      change inner ℂ (P x v) z = 0 at hu
      change cutLine (P x) (P x v) z = 0 at ht
      rwa [cutLine_apply,hz,hu,mul_zero,zero_smul,sub_zero] at ht)
  change g.s k = h.bd.s k
  conv_rhs => rw [Bdl.s,he,newt_mul g.monic hi.monic]
  change g.s k = g.s k + hi.s k
  rw [hi.s_const hk,add_zero]
lemma Island.trim (h: Island P (a+1)) (hs: h.bd.s k ≠ 0) (hk: 0 < k)
    (hl: b ≤ a) (hd: finrank ℝ Z ≤ 2*(b+1)):
    ∃ Q: OnePoint Z → V →L[ℂ] V,∃ g: Island Q (b+1),g.bd.s k ≠ 0:=by
  induction a,hl using Nat.le_induction generalizing P with
  | base => exact ⟨P,h,hs⟩
  | succ a hl ih =>
    obtain ⟨v,hv⟩:=h.section' (by omega)
    exact ih (h.cut hv) ((h.cut_s hv hk).symm ▸ hs)
lemma Beach.adjust (h: Beach Z k) (hk: 0 < k) (hd: finrank ℝ Z ≤ 2*(b+1)):
    ∃ m: ℕ,∃ P: OnePoint Z → Bvec (m+1) →L[ℂ] Bvec (m+1),
      ∃ g: Island P (b+1),g.bd.s k ≠ 0:=by
  obtain ⟨m,a,P,hp,hs⟩:=h
  rcases le_or_gt b a with ha | ha
  · exact ⟨m,hp.trim hs hk ha hd⟩
  let d:=b-(a+1)
  let U:=Bvec (d+1)
  let W:=Bvec (m+(d+1)+1)
  have hu: finrank ℂ U = d+1:=bdim _
  let e: W ≃L[ℂ] Bvec (m+1) × U:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod,hu,show finrank ℂ W = m+(d+1)+1 from bdim _,
      show finrank ℂ (Bvec (m+1)) = m+1 from bdim _]; omega)
  let I:=ContinuousLinearMap.id ℂ U
  let Q (x: OnePoint Z):=sumOp e.toContinuousLinearMap e.symm.toContinuousLinearMap (P x) I
  have hq: b+1 = a+1+(d+1):=by omega
  have hi:=cid_bd (X:=OnePoint Z) hu
  have hb: Bdl Q (b+1):=sumOp_bd hp.bd hi continuous_const continuous_const
    (fun _ ↦ e.apply_symm_apply) hq
  refine ⟨m+(d+1),Q,⟨hb,sumOp_sm contDiff_const contDiff_const hp.smooth contDiff_const,
    hp.far.mono fun x hx ↦ by simp only [Q,hx]⟩,?_⟩
  change hb.s k ≠ 0
  rw [show hb.s k = hp.bd.s k + hi.s k from
    sumOp_s hp.bd hi (F:=fun _ ↦ e.toContinuousLinearMap)
      (G:=fun _ ↦ e.symm.toContinuousLinearMap) continuous_const continuous_const
      (fun _ ↦ e.apply_symm_apply) hq k,hi.s_const hk,add_zero]
  exact hs
lemma adjusted (k b: ℕ) (hk: k ≤ b):
    ∃ (Z: Type) (_: NormedAddCommGroup Z) (_: NormedSpace ℝ Z) (_: FiniteDimensional ℝ Z)
      (_: TopologicalSpace.MetrizableSpace (OnePoint Z)),finrank ℝ Z = 2*(k+1) ∧
      ∃ m: ℕ,∃ P: OnePoint Z → Bvec (m+1) →L[ℂ] Bvec (m+1),
        ∃ g: Island P (b+1),g.bd.s (k+1) ≠ 0:=by
  letI:=point_metric ℂ
  obtain ⟨q,l⟩:=circle_ray
  obtain ⟨Z,t,m,d,w,hz,h⟩:=l.island k
  have: Nontrivial Z:=Module.finrank_pos_iff.mp (by rw [hz]; positivity: 0 < finrank ℝ Z)
  exact ⟨Z,t,m,d,w,hz,h.adjust (Nat.succ_pos _) (by omega)⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U: Set X} {W: Set Y} {p: ℕ}
structure Shrink (U: Set X) where
  o: IsOpen U
  x: X
  mem: x ∈ U
  f: X × ℝ → X
  cont: ContinuousOn f (U ×ˢ univ)
  here: ∀ y ∈ U,∀ t,f (y,t) ∈ U
  start: ∀ y ∈ U,f (y,0) = x
  stop: ∀ y ∈ U,f (y,1) = y
lemma kill_const (a: X) (ha: a ∈ U) (hw: IsOpen W)
    {z: H U} (hz: pureH (p+1) z):
    act (show Arrow W U (fun _ ↦ a) from ⟨hw,continuousOn_const,fun _ _ ↦ ha⟩) z = 0:=by
  let r: Arrow (univ: Set Unit) U (fun _ ↦ a):=
    ⟨isOpen_univ,continuousOn_const,fun _ _ ↦ ha⟩
  let s: Arrow W (univ: Set Unit) (fun _ ↦ ()):=
    ⟨hw,continuousOn_const,fun _ _ ↦ trivial⟩
  change act (r.comp s) z = 0
  rw [← act_comp r s,H_pt_zero (hz.act r),map_zero]
lemma Shrink.vanish (s: Shrink U) {z: H U} (hz: pureH (p+1) z): z = 0:=by
  conv_lhs => rw [← res_refl s.o z]
  exact (act_hom (incH s.o Subset.rfl)
    (show Arrow U U (fun _ ↦ s.x) from ⟨s.o,continuousOn_const,fun _ _ ↦ s.mem⟩)
    (fun t ↦ s.f (t.1,1-t.2)) (s.cont.comp (by fun_prop) (fun _ ht ↦ ⟨ht.1,trivial⟩))
    (fun y hy t ↦ s.here y hy _) (fun y hy ↦ by simpa using s.stop y hy)
    (fun y hy ↦ by simpa using s.start y hy) z).trans (kill_const s.x s.mem s.o hz)
def Shrink.prod (s: Shrink U) (t: Shrink W): Shrink (U ×ˢ W) where
  o:=s.o.prod t.o
  x:=(s.x,t.x)
  mem:=⟨s.mem,t.mem⟩
  f r:=(s.f (r.1.1,r.2),t.f (r.1.2,r.2))
  cont:=(s.cont.comp (by fun_prop) (fun _ h ↦ ⟨h.1.1,h.2⟩)).prodMk
    (t.cont.comp (by fun_prop) (fun _ h ↦ ⟨h.1.2,h.2⟩))
  here _ h _:=⟨s.here _ h.1 _,t.here _ h.2 _⟩
  start _ h:=Prod.ext (s.start _ h.1) (t.start _ h.2)
  stop _ h:=Prod.ext (s.stop _ h.1) (t.stop _ h.2)
def contract_range {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {i: A → X} (hi: Topology.IsOpenEmbedding i) (he: range i = U): Shrink U:=by
  subst U
  let j:=invFun i
  have hj:=leftInverse_invFun hi.injective
  have hc: ContinuousOn j (range i):=hi.isEmbedding.continuousOn_iff.mpr
    (continuousOn_id.congr (by rintro _ ⟨a,rfl⟩; simp [j,hj a]))
  exact ⟨hi.isOpen_range,i 0,mem_range_self _,fun r ↦ i (r.2 • j r.1),
    hi.continuous.comp_continuousOn (continuous_snd.continuousOn.smul
      (hc.comp continuous_fst.continuousOn fun _ hx ↦ hx.1)),
    fun _ _ _ ↦ mem_range_self _,fun _ _ ↦ by simp,by rintro _ ⟨a,rfl⟩; simp [j,hj a]⟩
def ExtH (U: Set X) (p: ℕ) (ho: IsOpen U): Prop:=
  ∀ ⦃z: H U⦄,pureH p z → ∃ w,pureH p w ∧ res ho (subset_univ U) w = z
lemma prod_extend [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    (s: Shrink U) (t: Shrink W) (A: Set (X × Y)) (ha: IsOpen A)
    (he: U ×ˢ (univ: Set Y) ∪ (univ: Set X) ×ˢ W = A): ExtH A (p+2) ha:=by
  let m: MV A (U ×ˢ univ) (univ ×ˢ W) (U ×ˢ W):=
    ⟨s.o.prod isOpen_univ,isOpen_univ.prod t.o,he,by ext; simp⟩
  intro z hz
  let a: Arrow (univ: Set (X × Y)) A (fun p ↦ (s.x,p.2)):=
    ⟨isOpen_univ,by fun_prop,fun _ _ ↦ m.uo ⟨s.mem,trivial⟩⟩
  let b: Arrow (univ: Set (X × Y)) A (fun p ↦ (p.1,t.x)):=
    ⟨isOpen_univ,by fun_prop,fun _ _ ↦ m.wo ⟨trivial,t.mem⟩⟩
  let u:=subset_univ A
  have hu: res m.u m.uo (res ha u (act a z + act b z)) = res m.u m.uo z:=by
    rw [res_comp,map_add,res_act,res_act]
    have h1:=act_hom (a.onSet m.u (subset_univ _)) (incH m.u m.uo)
      (fun p ↦ (s.f (p.1.1,p.2),p.1.2))
      ((s.cont.comp (by fun_prop) fun _ h ↦ ⟨h.1.1,h.2⟩).prodMk (by fun_prop))
      (fun _ h _ ↦ m.uo ⟨s.here _ h.1 _,trivial⟩)
      (fun _ h ↦ Prod.ext (s.start _ h.1) rfl) (fun _ h ↦ Prod.ext (s.stop _ h.1) rfl) z
    have h2:=act_hom
      (show Arrow (U ×ˢ (univ: Set Y)) A (fun _ ↦ (s.x,t.x)) from
        ⟨m.u,continuousOn_const,fun _ _ ↦ m.uo ⟨s.mem,trivial⟩⟩)
      (b.onSet m.u (subset_univ _)) (fun p ↦ (s.f (p.1.1,p.2),t.x))
      ((s.cont.comp (by fun_prop) fun _ h ↦ ⟨h.1.1,h.2⟩).prodMk continuousOn_const)
      (fun _ h _ ↦ m.uo ⟨s.here _ h.1 _,trivial⟩)
      (fun _ h ↦ Prod.ext (s.start _ h.1) rfl) (fun _ h ↦ Prod.ext (s.stop _ h.1) rfl) z
    rw [h1,← h2,kill_const (s.x,t.x) (m.uo ⟨s.mem,trivial⟩) m.u hz,add_zero]
    rfl
  have hw: res m.w m.wo (res ha u (act a z + act b z)) = res m.w m.wo z:=by
    rw [res_comp,map_add,res_act,res_act]
    have h1:=act_hom (b.onSet m.w (subset_univ _)) (incH m.w m.wo)
      (fun p ↦ (p.1.1,t.f (p.1.2,p.2)))
      ((show ContinuousOn (fun p: (X × Y) × ℝ ↦ p.1.1) (_ ×ˢ univ) from by fun_prop).prodMk
        (t.cont.comp (by fun_prop) fun _ h ↦ ⟨h.1.2,h.2⟩))
      (fun _ h _ ↦ m.wo ⟨trivial,t.here _ h.2 _⟩)
      (fun _ h ↦ Prod.ext rfl (t.start _ h.2)) (fun _ h ↦ Prod.ext rfl (t.stop _ h.2)) z
    have h2:=act_hom
      (show Arrow ((univ: Set X) ×ˢ W) A (fun _ ↦ (s.x,t.x)) from
        ⟨m.w,continuousOn_const,fun _ _ ↦ m.uo ⟨s.mem,trivial⟩⟩)
      (a.onSet m.w (subset_univ _)) (fun p ↦ (s.x,t.f (p.1.2,p.2)))
      (continuousOn_const.prodMk (t.cont.comp (by fun_prop) fun _ h ↦ ⟨h.1.2,h.2⟩))
      (fun _ h _ ↦ m.wo ⟨trivial,t.here _ h.2 _⟩)
      (fun _ h ↦ Prod.ext rfl (t.start _ h.2)) (fun _ h ↦ Prod.ext rfl (t.stop _ h.2)) z
    rw [← h2,h1,kill_const (s.x,t.x) (m.uo ⟨s.mem,trivial⟩) m.w hz,zero_add]
    rfl
  refine ⟨_,(hz.act a).add (hz.act b),sub_eq_zero.mp ?_⟩
  obtain ⟨y,hy,he⟩:=m.from_D ((((hz.act a).add (hz.act b)).act (incH ha u)).sub hz)
    (by rw [map_sub]; exact sub_eq_zero.mpr hu) (by rw [map_sub]; exact sub_eq_zero.mpr hw)
  exact he.symm.trans (by rw [(s.prod t).vanish hy,map_zero])
lemma MV.loc_inj [CompletelyNormalSpace X] [CompletelyNormalSpace Y]
    {A B C: Set X} {D E F: Set Y} (m: MV univ A B C) (n: MV univ D E F)
    (a: Shrink A) (b: ExtH B (p+1) m.w) (d: Shrink D) (e: Shrink E)
    {f: X → Y} (hf: Continuous f) (hu: Arrow A D f) (hw: Arrow B E f)
    (ht: Arrow C F f) (hi: Injective (act ht))
    {z: H (univ: Set Y)} (hz: pureH (p+2) z)
    (he: act (Arrow.all hf) z = 0): z = 0:=by
  obtain ⟨r,hr,rfl⟩:=n.from_D hz (d.vanish (hz.act _)) (e.vanish (hz.act _))
  rw [← m.natural n (Arrow.all hf) hu hw ht] at he
  obtain ⟨x,y,hx,hy,hxy⟩:=m.to_D (hr.act ht) he
  obtain ⟨v,hv,rfl⟩:=b hy
  have hv0: res m.t m.tw (res m.w (subset_univ B) v) = 0:=by
    rw [res_comp,← res_comp m.u m.t m.uo m.tu]
    have hk: res m.u m.uo v = 0:=a.vanish (hv.act (incH m.u m.uo))
    rw [hk,map_zero]
  rw [a.vanish hx,map_zero,hv0,sub_zero] at hxy
  rw [hi (hxy.symm.trans (map_zero _).symm),map_zero]
lemma inj_crush [T2Space X] [CompletelyNormalSpace X]
    {A: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace.MetrizableSpace (OnePoint A)]
    {i: A → X} (hi: Topology.IsOpenEmbedding i)
    (h: ExtH ({i 0}ᶜ: Set X) (p+1) isClosed_singleton.isOpen_compl)
    (e: Shrink ({((0: A): OnePoint A)}ᶜ: Set (OnePoint A)))
    {z: H (univ: Set (OnePoint A))} (hz: pureH (p+2) z)
    (he: act (Arrow.all (crush_cont hi)) z = 0): z = 0:=by
  let j:=(OnePoint.some: A → OnePoint A)
  have hj: Topology.IsOpenEmbedding j:=OnePoint.isOpenEmbedding_coe
  let m: MV univ (range i) {i 0}ᶜ (range i ∩ {i 0}ᶜ):=
    ⟨hi.isOpen_range,isClosed_singleton.isOpen_compl,
      by ext x; simp only [mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]; exact or_iff_not_imp_right.mpr (fun h ↦ by rw [not_not] at h; rw [h]; exact mem_range_self _),rfl⟩
  let n: MV univ (range j) {j 0}ᶜ (range j ∩ {j 0}ᶜ):=
    ⟨hj.isOpen_range,isClosed_singleton.isOpen_compl,
      by ext x; simp only [mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]; exact or_iff_not_imp_right.mpr (fun h ↦ by rw [not_not] at h; rw [h]; exact mem_range_self _),rfl⟩
  have hu: Arrow (range i) (range j) (crush i):=by
    refine ⟨m.u,(crush_cont hi).continuousOn,?_⟩
    rintro _ ⟨v,rfl⟩
    exact ⟨v,(crush_on hi v).symm⟩
  have hw: Arrow {i 0}ᶜ {j 0}ᶜ (crush i):=by
    refine ⟨m.w,(crush_cont hi).continuousOn,?_⟩
    intro x hx
    by_cases ha: x ∈ range i
    · obtain ⟨v,rfl⟩:=ha
      rw [crush_on hi]
      exact fun h0 ↦ hx (congrArg i (hj.injective h0))
    rw [crush_off ha]
    exact fun h0 ↦ OnePoint.infty_ne_coe _ h0
  have ht: Arrow (range i ∩ {i 0}ᶜ) (range j ∩ {j 0}ᶜ) (crush i):=
    ⟨m.t,(crush_cont hi).continuousOn,fun _ hx ↦ ⟨hu.maps hx.1,hw.maps hx.2⟩⟩
  apply m.loc_inj n (contract_range hi rfl) h (contract_range hj rfl) e
    (crush_cont hi) hu hw ht _ hz he
  have hr: Arrow (range j ∩ {j 0}ᶜ) (range i ∩ {i 0}ᶜ) (i ∘ invFun j):=by
    refine ⟨n.t,hi.continuous.comp_continuousOn ?_,?_⟩
    · apply hj.isEmbedding.continuousOn_iff.mpr
      exact continuousOn_id.congr (by rintro _ ⟨⟨a,rfl⟩,_⟩; simp [leftInverse_invFun hj.injective a])
    rintro _ ⟨⟨a,rfl⟩,hn⟩
    rw [comp_apply,leftInverse_invFun hj.injective a]
    exact ⟨mem_range_self _,fun ha ↦ hn (congrArg j (hi.injective ha))⟩
  refine LeftInverse.injective (g:=act hr) fun x ↦ ?_
  rw [act_comp]
  apply act_id
  rintro _ ⟨⟨v,rfl⟩,_⟩
  simp only [comp_apply,leftInverse_invFun hj.injective v,crush_on hi]
  rfl
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module Metric
open scoped InnerProductSpace RealInnerProductSpace
section
variable {D F Z: Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A: Set D}
lemma smooth_from_local (ha: IsClosed A) (g: ↥A → F)
    (h: ∀ a: ↥A,∃ U ∈ 𝓝 a.val,∃ f: D → F,ContDiffOn ℝ ∞ f U ∧
      ∀ b: ↥A,b.val ∈ U → f b.val = g b):
    ∃ f: D → F,ContDiff ℝ ∞ f ∧ ∀ b: ↥A,f b.val = g b:=by
  let t (x: D):={v: F | ∀ hx: x ∈ A,v = g ⟨x,hx⟩}
  have hc (x: D): Convex ℝ (t x):=by
    intro y hy z hz a b _ _ he hx
    rw [hy hx,hz hx,← add_smul,he,one_smul]
  have hl (x: D): ∃ U ∈ 𝓝 x,∃ f: D → F,
      ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f U ∧ ∀ y ∈ U,f y ∈ t y:=by
    by_cases hx: x ∈ A
    · obtain ⟨U,hu,f,hf,he⟩:=h ⟨x,hx⟩
      exact ⟨U,hu,f,contMDiffOn_iff_contDiffOn.mpr hf,fun y hy h ↦ he ⟨y,h⟩ hy⟩
    exact ⟨Aᶜ,ha.isOpen_compl.mem_nhds hx,fun _ ↦ 0,contMDiffOn_const,
      fun _ hy h ↦ (hy h).elim⟩
  obtain ⟨f,hf⟩:=exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,D) hc hl
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,fun a ↦ hf a a.property⟩
lemma extend_crush {i: Z → ↥A} (ha: IsClosed A) (hi: Topology.IsOpenEmbedding i)
    (P: OnePoint Z → F) (hs: ContDiff ℝ ∞ (fun z: Z ↦ P z))
    (hn: ∀ᶠ z in 𝓝 OnePoint.infty,P z = P OnePoint.infty)
    (U: Set D) (g: D → Z) (ho: IsOpen U) (hg: ContDiffOn ℝ ∞ g U)
    (he: ∀ a: ↥A,a.val ∈ U ↔ a ∈ range i) (hl: ∀ x,g (i x).val = x):
    ∃ f: D → F,ContDiff ℝ ∞ f ∧ ∀ b: ↥A,f b.val = P (crush i b):=by
  apply smooth_from_local ha (P ∘ crush i)
  intro a
  by_cases h: a ∈ range i
  · refine ⟨U,ho.mem_nhds ((he a).mpr h),_,hs.comp_contDiffOn hg,?_⟩
    intro b hb
    obtain ⟨z,rfl⟩:=(he b).mp hb
    simp only [comp_apply,hl,crush_on hi]
  have ht:=(crush_cont hi).continuousAt (x:=a)
  rw [ContinuousAt,crush_off h] at ht
  obtain ⟨u,hu,hm⟩:=(mem_nhds_subtype A a _).mp (ht.eventually hn)
  exact ⟨u,hu,fun _ ↦ P OnePoint.infty,contDiffOn_const,fun b hb ↦ (hm hb).symm⟩
end
abbrev Sp (k: ℕ):=↥(sphere (0: Rvec (k+1)) 1)
def shrink_sp {k: ℕ} (v: Sp k): Shrink ({v}ᶜ: Set (Sp k)):=by
  haveI: Fact (finrank ℝ (Rvec (k+1)) = k+1):=⟨by simp [Rvec]⟩
  let e:=(stereographic' k v).symm
  have h: e.source = univ:=stereographic'_target v
  apply contract_range (e.isOpenEmbedding h)
  rw [← image_univ,← h,e.image_source_eq_target]
  exact stereographic'_source v
def shrink_point {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (w: OnePoint Z): Shrink ({w}ᶜ: Set (OnePoint Z)):=by
  let n:=finrank ℝ Z
  let e: Z ≃L[ℝ] Rvec n:=ContinuousLinearEquiv.ofFinrankEq (by simp [Rvec,n])
  let v: Sp n:=Classical.choice (show Nonempty (Sp n) from
    Set.nonempty_coe_sort.mpr ((NormedSpace.sphere_nonempty (x:=(0:Rvec (n+1)))).mpr zero_le_one))
  let r:=e.toHomeomorph.onePointCongr.trans (polar v)
  haveI: Fact (finrank ℝ (Rvec (n+1)) = n+1):=⟨by simp [Rvec]⟩
  let f:=(stereographic' n (r w)).symm
  have h: f.source = univ:=stereographic'_target (r w)
  apply contract_range (r.symm.isOpenEmbedding.comp (f.isOpenEmbedding h))
  rw [range_comp,← image_univ,← h,f.image_source_eq_target,
    show f.target = {r w}ᶜ from stereographic'_source _]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ h
    exact hy (r.symm.injective (h.trans (r.symm_apply_apply w).symm))
  exact fun hx ↦ ⟨r x,fun h ↦ hx (r.injective h),r.symm_apply_apply x⟩
lemma stereo_plane (k: ℕ):
    ∃ (i: Rvec k → Sp k) (U: Set (Rvec (k+1))) (g: Rvec (k+1) → Rvec k),
      Topology.IsOpenEmbedding i ∧ IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ a: Sp k,a.val ∈ U ↔ a ∈ range i) ∧ ∀ z,g (i z).val = z:=by
  obtain ⟨v,hv⟩:=(NormedSpace.sphere_nonempty (x:=(0:Rvec (k+1)))).mpr zero_le_one
  have h: ‖v‖ = 1:=norm_eq_of_mem_sphere ⟨v,hv⟩
  haveI: Fact (finrank ℝ (Rvec (k+1)) = k+1):=⟨by simp [Rvec]⟩
  let f:=(stereographic h).symm
  let e: Rvec k ≃L[ℝ] ↥(ℝ ∙ v)ᗮ:=ContinuousLinearEquiv.ofFinrankEq (by
    have hv': v ≠ 0:=by intro hv'; simp [hv'] at h
    rw [Submodule.finrank_orthogonal_span_singleton (n:=k) hv']; simp [Rvec])
  let U:={x | innerSL ℝ v x ≠ 1}
  have hu: f.source = univ:=stereographic_target h
  refine ⟨f ∘ e,U,e.symm ∘ stereoToFun v,
    (f.isOpenEmbedding hu).comp e.toHomeomorph.isOpenEmbedding,
    isOpen_ne_fun (innerSL ℝ v).continuous continuous_const,
    e.symm.contDiff.comp_contDiffOn contDiffOn_stereoToFun,?_,?_⟩
  · intro a
    rw [range_comp,e.surjective.range_eq,← hu,f.image_source_eq_target,
      show f.target = {(⟨v,hv⟩: Sp k)}ᶜ from stereographic_source h]
    change inner ℝ v a.val ≠ 1 ↔ a ≠ ⟨v,hv⟩
    rw [Ne,inner_eq_one_iff_of_norm_eq_one h (norm_eq_of_mem_sphere a)]
    simp [Subtype.ext_iff,eq_comm]
  intro z
  have hl: stereoToFun v (f (e z)).val = e z:=f.left_inv (by rw [hu]; trivial)
  simp only [comp_apply,hl,e.symm_apply_apply]
def pairSp (k l: ℕ):=
  sphere (0: Rvec (k+1)) 1 ×ˢ sphere (0: Rvec (l+1)) 1
variable {Z: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)] {k l p: ℕ}
lemma pair_inj {i: Z → Sp k × Sp l} (hi: Topology.IsOpenEmbedding i)
    (r: ↥(pairSp k l) ≃ₜ Sp k × Sp l)
    {x: EH (OnePoint Z)} (hx: pureH (p+3) (incE _ x)) (hn: x ≠ 0):
    eact ((crush_cont hi).comp r.continuous) x ≠ 0:=by
  intro he
  let a:=i 0
  have hg: ExtH ({i 0}ᶜ: Set (Sp k × Sp l)) (p+2) isClosed_singleton.isOpen_compl:=by
    apply prod_extend (shrink_sp a.1) (shrink_sp a.2)
    ext b
    simp only [mem_union,mem_prod,mem_compl_iff,mem_singleton_iff,mem_univ,and_true,true_and]
    change (¬ b.1 = a.1) ∨ (¬ b.2 = a.2) ↔ ¬ b = a
    rw [← not_and_or,Prod.ext_iff]
  apply hn
  apply incE_inj
  rw [map_zero]
  apply inj_crush hi hg (shrink_point _) hx
  rw [← eact_comp (crush_cont hi) r.continuous] at he
  have he':=congrArg (eact r.symm.continuous) he
  rw [map_zero,eact_comp,eact_congr _ continuous_id (fun y ↦ r.apply_symm_apply y),eact_id] at he'
  rw [← incE_act (crush_cont hi),he',map_zero]
lemma crush_product {F: Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd: finrank ℝ Z = k+l) (P: OnePoint Z → F)
    (hs: ContDiff ℝ ∞ (fun z: Z ↦ P z))
    (hn: ∀ᶠ z in 𝓝 OnePoint.infty,P z = P OnePoint.infty)
    {x: EH (OnePoint Z)} (hx: pureH (p+3) (incE _ x)) (hne: x ≠ 0):
    ∃ (f: ↥(pairSp k l) → OnePoint Z) (hf: Continuous f)
      (G: Rvec (k+1) × Rvec (l+1) → F),ContDiff ℝ ∞ G ∧
      (∀ a: ↥(pairSp k l),G a.val = P (f a)) ∧ eact hf x ≠ 0:=by
  obtain ⟨i,U,u,hi,hu,hdu,hui,hiu⟩:=stereo_plane k
  obtain ⟨j,W,w,hj,hw,hdw,hwj,hjw⟩:=stereo_plane l
  let r: ↥(pairSp k l) ≃ₜ Sp k × Sp l:=Homeomorph.Set.prod _ _
  let e: Z ≃L[ℝ] Rvec k × Rvec l:=ContinuousLinearEquiv.ofFinrankEq
    (by simp [Rvec,hd,finrank_prod])
  let t:=Prod.map i j ∘ e
  have ht: Topology.IsOpenEmbedding t:=(hi.prodMap hj).comp e.toHomeomorph.isOpenEmbedding
  let a:=r.symm ∘ t
  have ha: Topology.IsOpenEmbedding a:=r.symm.isOpenEmbedding.comp ht
  have he: ∀ b: ↥(pairSp k l),b.val ∈ U ×ˢ W ↔ b ∈ range a:=by
    intro b
    have hm: b ∈ range a ↔ r b ∈ range t:=by
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z,(r.apply_symm_apply _).symm⟩
      rintro ⟨z,h⟩
      exact ⟨z,by rw [show a z = r.symm (t z) from rfl,h,r.symm_apply_apply]⟩
    rw [hm,show range t = range i ×ˢ range j by
      rw [show t = Prod.map i j ∘ e from rfl,range_comp,e.surjective.range_eq,image_univ,
        range_prodMap]]
    exact and_congr (hui (r b).1) (hwj (r b).2)
  let g:=e.symm ∘ Prod.map u w
  have hg: ContDiffOn ℝ ∞ g (U ×ˢ W):=
    e.symm.contDiff.comp_contDiffOn ((hdu.comp contDiffOn_fst (fun _ h ↦ h.1)).prodMk
      (hdw.comp contDiffOn_snd (fun _ h ↦ h.2)))
  have hl (z: Z): g (a z).val = z:=by
    change e.symm (u (i (e z).1).val,w (j (e z).2).val) = z
    rw [hiu,hjw,Prod.mk.eta,e.symm_apply_apply]
  obtain ⟨G,hG,hGe⟩:=extend_crush (isClosed_sphere.prod isClosed_sphere) ha P hs hn
    _ g (hu.prod hw) hg he hl
  refine ⟨crush t ∘ r,(crush_cont ht).comp r.continuous,G,hG,?_,pair_inj ht r hx hne⟩
  intro b
  rw [hGe,comp_apply]
  by_cases hb: b ∈ range a
  · obtain ⟨z,rfl⟩:=hb
    rw [crush_on ha,show r (a z) = t z from r.apply_symm_apply _,crush_on ht]
  have hm: r b ∉ range t:=by
    rintro ⟨z,h⟩
    exact hb ⟨z,by rw [show a z = r.symm (t z) from rfl,h,r.symm_apply_apply]⟩
  rw [crush_off hb,crush_off hm]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set Filter MO362233Germ
open scoped Manifold ContDiff Topology
open Module Metric
section
variable {Z V: Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [TopologicalSpace.MetrizableSpace (OnePoint Z)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {X: Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {c a d r n k l: ℕ}
lemma polar_punct (hd: finrank ℝ Z = d):
    ∃ (e: OnePoint Z → ↥(punct (Rvec (d+1)))) (g: ↥(punct (Rvec (d+1))) → OnePoint Z),
      Continuous e ∧ Continuous g ∧ LeftInverse g e:=by
  let t: Z ≃L[ℝ] Rvec d:=ContinuousLinearEquiv.ofFinrankEq (by simp [Rvec,hd])
  obtain ⟨v,hv⟩:=(NormedSpace.sphere_nonempty (x:=(0:Rvec (d+1)))).mpr zero_le_one
  let E:=t.toHomeomorph.onePointCongr.trans (polar ⟨v,hv⟩)
  let i: Sp d → ↥(punct (Rvec (d+1))):=
    fun v ↦ ⟨v.val,show v.val ≠ 0 from norm_pos_iff.mp (by rw [norm_eq_of_mem_sphere v]; norm_num)⟩
  let p: ↥(punct (Rvec (d+1))) → Sp d:=
    fun z ↦ ⟨NormedSpace.normalize z.val,by
      rw [mem_sphere,dist_zero_right,NormedSpace.norm_normalize z.property]⟩
  have hi: Continuous i:=continuous_subtype_val.subtype_mk _
  have hp: Continuous p:=((continuous_subtype_val.norm.inv₀ (fun z ↦
    norm_ne_zero_iff.mpr (show z.val ≠ 0 from z.property))).smul continuous_subtype_val).subtype_mk _
  refine ⟨i ∘ E,E.symm ∘ p,hi.comp E.continuous,E.symm.continuous.comp hp,?_⟩
  intro z
  have he: p (i (E z)) = E z:=Subtype.ext
    (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _))
  rw [comp_apply,comp_apply,he,E.symm_apply_apply]
lemma top_power {P: X → V →L[ℂ] V} (hp: Bdl P (a+1)) (hc: 0 < c) (hr: c ≤ a+1)
    (hn: n = a+c) (hs: hp.s c ≠ 0)
    (he: exi P ^ (a+1) = (c:ℚ)⁻¹ • (epR P (hp.s c) * exi P ^ (a+1-c))):
    exi P ^ n ≠ 0:=by
  intro hz
  rw [show n = (a+1)+(c-1) by omega,pow_add,he,smul_mul_assoc,mul_assoc,← pow_add,
    show a+1-c+(c-1) = a by omega] at hz
  have ht:=(smul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (show (c:ℚ) ≠ 0 by exact_mod_cast hc.ne'))
  apply hs
  apply incE_inj
  rw [map_zero]
  apply (hp.basis (2*c+2*a)).inject le_rfl (hp.s_pure c) le_rfl
  rw [← incE_pr,← incE_xi,← map_pow,← map_mul,ht,map_zero]
lemma top_cycle {P: X → V →L[ℂ] V} (hd: d+1 = 2*n) (hne: exi P ^ n ≠ 0):
    ∃ z: Cochain (CPt V) (d+1),Cocycle z ∧ ¬∃ b: Cochain (GeoR P) d,
      ∀ t: Simplex (GeoR P) (d+1),Continuous t → z (fun i ↦ (t i).val.2) = delta b t:=by
  have ht:=(oneR_pure (V:=V)).pow n
  rw [← hd] at ht
  obtain ⟨z,hz,he⟩:=ht.cycle
  refine ⟨z,hz,?_⟩
  intro hb
  let f:=lineR P
  have hf:=lineR_cont P
  have he': Cocycle (pull f z):=fun t h ↦ hz _ (hf.comp h)
  have hu:=(real_exact he').mpr hb
  rw [← act_cls (Arrow.all hf) (real_cls hz),he,map_pow] at hu
  apply hne
  apply incE_inj
  rw [map_pow,incE_xi,map_zero]
  have hq:=congrArg (act (Arrow.all (geoHome P).symm.continuous)) hu
  rw [map_pow,map_zero,act_comp,pull_oneR] at hq
  exact hq
lemma island_product {P: OnePoint Z → V →L[ℂ] V} (hp: Island P (a+1))
    (hc: 2 ≤ c) (hr: c ≤ a+1) (hd: finrank ℝ Z = 2*c) (hl: k+l = 2*c)
    (hs: hp.bd.s c ≠ 0):
    ∃ G: Rvec (k+1) × Rvec (l+1) → V →L[ℂ] V,ContDiff ℝ ∞ G ∧
      Bdl (fun x: ↥(pairSp k l) ↦ G x.val) (a+1) ∧
      (∃ (f: C(↥(pairSp k l),↥(punct (Rvec (2*c+1)))))
        (Q: C(↥(punct (Rvec (2*c+1))),V →L[ℂ] V)),
        (∀ b: ↥(pairSp k l),G b.val = Q (f b)) ∧ Bdl Q (a+1)) ∧
      exi (fun x: ↥(pairSp k l) ↦ G x.val) ^ (a+c) ≠ 0:=by
  have hx:=hp.bd.s_pure c
  rw [show 2*c = 2*c-3+3 by omega] at hx
  obtain ⟨f,hf,G,hG,he,hne⟩:=crush_product (hd.trans hl.symm) P hp.smooth hp.far hx hs
  obtain ⟨e,g,he',hg,hge⟩:=polar_punct hd
  let F:=fun b: ↥(pairSp k l) ↦ G b.val
  have heF: F = P ∘ f:=funext he
  have hb: Bdl F (a+1):=heF.symm ▸ hp.bd.pull hf
  have hQ:=hp.bd.pull hg
  have h: ∀ b: ↥(pairSp k l),G b.val = (P ∘ g) ((e ∘ f) b):=
    fun b ↦ by rw [comp_apply,comp_apply,hge _,he]
  refine ⟨G,hG,hb,⟨⟨e ∘ f,he'.comp hf⟩,⟨P ∘ g,hQ.cont⟩,h,hQ⟩,?_⟩
  have hy:=sphere_only (Rvec (2*c+1)) (by omega: 0 < c) (by simp [Rvec])
  have hpow:=(sparse_pull hy hb hQ (he'.comp hf) h (by omega) hr).2
  apply top_power hb (by omega: 0 < c) hr rfl _ hpow
  have aux {T: ↥(pairSp k l) → V →L[ℂ] V} (ht: Bdl T (a+1)) (et: T = P ∘ f):
      ht.s c ≠ 0:=by
    subst T
    rw [show ht.s c = _ from hp.bd.s_pull hf c]
    exact hne
  exact aux hb heF
end
theorem witness_main:
 ∀ k n j:ℕ,k=0∧n=0∧j=0 ∨ 0<k∧k≤n∧n+1<j →
 let c:=n+2
 let r:=if j=0 then 1 else 2*j-(n+1)
 let S:=fun i ↦ EuclideanSpace ℝ (Fin (i+1))
 let B:Set (S k × S (2*c-k)):=if k=0 then {(0,0)} else (sphere (0:S k) 1 ×ˢ sphere (0:S (2*c-k)) 1)
 let V:=fun i ↦ EuclideanSpace ℂ (Fin (i+1))
 let L:=fun i ↦ V i →L[ℂ] V i
 let R:=fun i ↦ {p:L i // ∃ v:V i,v≠0 ∧ (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v=p}
 ∃ (m:ℕ)(P:S k × S (2*c-k) → L m),ContDiff ℝ ∞ P ∧
 (∀ b∈B,P b ∘L P b=P b ∧ finrank ℂ (P b).range=r) ∧
 let Y:={z:↥B × R m // P z.1 ∘L z.2.val=z.2.val}
 let U:={x:S (2*c)//x≠0}
 (j≠0→(∃ (f:C(↥B,U))(Q:C(U,L m)),(∀ b:↥B,P b.val=Q (f b))∧
 (∀ x,Q x ∘L Q x=Q x ∧ finrank ℂ (Q x).range=r)) ∧
 (∃ z:Cochain (R m) (4*(j-1)+4),Cocycle z ∧ ¬∃ b:Cochain Y (4*(j-1)+3),∀ t:Simplex Y (4*(j-1)+4),
 Continuous t→z (fun i↦(t i).val.2)=delta b t)):=by
  intro k n j h
  dsimp only
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hk,hn,hj⟩
  · let I:=ContinuousLinearMap.id ℂ (Bvec 1)
    refine ⟨0,fun _ ↦ I,contDiff_const,fun b _ ↦ ⟨rfl,?_⟩,fun h ↦ (h rfl).elim⟩
    exact (cid_bd (X:=Unit) (bdim 1)).rk ()
  have hj': j ≠ 0:=by omega
  rw [if_neg hk.ne',if_neg hj']
  let a:=2*j-(n+2)
  obtain ⟨Z,t,w,d,z,hd,m,P,hP,hne⟩:=adjusted (n+1) a (by unfold a; omega)
  obtain ⟨G,hG,hb,⟨f,Q,hQ,hbQ⟩,hx⟩:=
    island_product hP (by omega: 2 ≤ n+2) (by unfold a; omega) hd
      (by omega: k+(2*(n+2)-k) = 2*(n+2)) hne
  have hr: a+1 = 2*j-(n+1):=by unfold a; omega
  refine ⟨m,G,hG,?_,fun _ ↦ ⟨⟨f,Q,hQ,?_⟩,?_⟩⟩
  · intro b hb'
    let p: ↥(pairSp k (2*(n+2)-k)):=⟨b,hb'⟩
    exact ⟨ContinuousLinearMap.ext (hb.idem p),(hb.rk p).trans hr⟩
  · intro b
    exact ⟨ContinuousLinearMap.ext (hbQ.idem b),(hbQ.rk b).trans hr⟩
  exact top_cycle (d:=4*(j-1)+3) (by unfold a; omega) hx
end MO362233Gauss
end

theorem OMA.solution: OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3:=MO362233Gauss.witness_main
