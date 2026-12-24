import OMAReductions.R_mse_4815847_R1

-- Credit: @YOHSUKE-TAKAHASHI
/-!
For each cone of directions, a pivot certifies that both closed half-planes
through it contain more than half of the total weight. Both cone endpoints
are checked. Row reflection and exchange of sides cover the other directions.
The certificates encode only pivot runs and exceptions. Every majority
inequality and the entire cover are checked in the kernel.
-/
namespace PascalCut

open Finset OMA.S_mse_4815847

def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2

def total (n : ℕ) := 2^(n+1) - 2*(n+1)

def row (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then r.choose k else 0

theorem mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
  unfold mass entries row
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← he, sum_filter]


theorem mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n+1)]

def rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

theorem rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
theorem rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) :=
  sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

theorem full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he,
      sum_insert (by simp), Nat.choose_zero_right, rowPrefix]
  rw [hh,Nat.choose_self] at h
  omega

theorem total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass, entries, total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
    rw [h]
    have h₁ := full_row n
    have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n+1),pow_succ 2 n]
    omega

theorem complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
  rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega

theorem reflect_mass (n : ℕ) (u v d : ℤ) :
    mass n (u+v) (-v) d = mass n u v d := by
  rw [mass_rows,mass_rows]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  apply sum_nbij' (fun k => r-k) (fun k => r-k) <;> intro k hk <;> simp only [mem_Ioc] at * <;> try omega
  have hkr : k ≤ r := by omega
  rw [Nat.choose_symm hkr, Nat.cast_sub hkr]
  congr 1
  ring_nf

theorem rowPrefix_le_row {n k : ℕ} {u v d : ℤ} (hk : k ≤ n-1)
    (H : ∀ x, 0 < x → x ≤ k → u*(n:ℤ)+v*x ≤ d) :
    rowPrefix n k ≤ row n u v d := by
  unfold rowPrefix row
  calc
    _ = ∑ x ∈ Ioc 0 k, (if u*(n:ℤ)+v*x ≤ d then n.choose x else 0) := by
      apply sum_congr rfl
      intro x hx
      rw [if_pos (H x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)]
    _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2.trans hk⟩)


def base : Nat := 2^256
def ones : Nat := (2^(256*251)-1)/(base-1)
def packed (r : Nat) := (base+1)^r * ones
def val (r k : Nat) := ((packed r >>> (256*k)) % base) - 1

def checkRow (r : Nat) : Bool :=
  val (r+1) 0 == 0 && (List.range 250).all (fun k =>
    val (r+1) (k+1) == val r k + val r (k+1) + 1)

theorem rowPrefix_pascal (r k : ℕ) :
    rowPrefix (r+1) (k+1) = rowPrefix r k + rowPrefix r (k+1) + 1 := by
  induction k with
  | zero => simp [rowPrefix_step,rowPrefix_zero,Nat.choose_succ_succ,Nat.choose_zero_right]; omega
  | succ k ih =>
    rw [rowPrefix_step (r+1) (k+1),ih,rowPrefix_step r (k+1),Nat.choose_succ_succ]
    rw [rowPrefix_step r k]
    simp only [Nat.succ_eq_add_one]
    omega

theorem valid_of_checks (h0 : (List.range 251).all (fun k => val 0 k == 0))
    (hs : ∀ r, r < 250 → checkRow r) :
    ∀ r k, r ≤ 250 → k ≤ 250 → val r k = rowPrefix r k := by
  intro r
  induction r with
  | zero =>
    intro k _ hk
    have H := List.all_eq_true.mp h0 k (List.mem_range.mpr (by omega))
    have hz : rowPrefix 0 k = 0 := by
      unfold rowPrefix
      apply sum_eq_zero
      intro x hx
      exact Nat.choose_eq_zero_of_lt (mem_Ioc.mp hx).1
    simpa [hz] using H
  | succ r ih =>
    intro k hr hk
    obtain ⟨H₁,H₂⟩ := Bool.and_eq_true_iff.mp (hs r (by omega))
    cases k with
    | zero => simpa [rowPrefix_zero] using H₁
    | succ k =>
      have H := List.all_eq_true.mp H₂ k (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at H
      rw [H,ih k (by omega) (by omega),ih (k+1) (by omega) hk,rowPrefix_pascal]


structure Dir where
  a : ℤ
  b : ℕ

def Dir.atPt (s : Dir) (r k : ℕ) := s.a*(r:ℤ)+(s.b:ℤ)*k
def Dir.mirror (s : Dir) : Dir := ⟨-s.a-s.b,s.b⟩
def det (l h : Dir) := h.a*l.b-l.a*h.b
def loOk (l : Dir) (u v : ℤ) := l.a*v ≤ u*l.b
def hiOk (h : Dir) (u v : ℤ) := u*h.b ≤ h.a*v

theorem between {l h : Dir} {u v X Y : ℤ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : l.a*X+(l.b:ℤ)*Y ≤ 0) (h₂ : h.a*X+(h.b:ℤ)*Y ≤ 0) :
    u*X+v*Y ≤ 0 := by
  have m₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁
  have m₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h₂
  apply nonpos_of_mul_nonpos_right _ hd
  dsimp [det]
  linarith only [m₁,m₂]

theorem location {l h : Dir} {u v : ℤ} {i j r x : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : l.atPt r x ≤ l.atPt i j) (h₂ : h.atPt r x ≤ h.atPt i j) :
    u*(r:ℤ)+v*x ≤ u*i+v*j := by
  unfold Dir.atPt at h₁ h₂
  have H := between (X := (r:ℤ)-i) (Y := (x:ℤ)-j) hd hl hh
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [H]

def cap (s : Dir) (i j r : ℕ) : ℕ :=
  if s.b = 0 then
    if s.a*r ≤ s.a*i then r-1 else 0
  else ((s.atPt i j - s.a*r) / (s.b:ℤ)).toNat

theorem cap_safe (s : Dir) (i j r x : ℕ) (hx : 0 < x) (h : x ≤ cap s i j r) :
    s.atPt r x ≤ s.atPt i j := by
  unfold cap at h
  split at h
  next hb =>
    split at h
    next hh => simpa [Dir.atPt,hb] using hh
    next => omega
  next hb =>
    have hp : 0 < (s.b:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have he : (x:ℤ) ≤ (s.atPt i j-s.a*r)/(s.b:ℤ) := by omega
    have ht := (Int.le_ediv_iff_mul_le hp).mp he
    unfold Dir.atPt
    unfold Dir.atPt at ht
    linarith only [ht]

def roof (s : Dir) (i j r : ℕ) : Bool :=
  decide (s.a*2+s.b ≤ s.atPt i j) &&
    decide ((s.a+s.b)*r-s.b ≤ s.atPt i j)

theorem roof_safe {s : Dir} {i j r t x : ℕ} (hr : roof s i j r)
    (ht : t ≤ r) (hx : 0 < x) (hxt : x < t) : s.atPt t x ≤ s.atPt i j := by
  simp only [roof,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hx' : (x:ℤ) ≤ t-1 := by omega
  have hd := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg s.b)
  unfold Dir.atPt at hr ⊢
  by_cases h : 0 ≤ s.a+s.b
  · have he := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by exact_mod_cast ht) h
    linarith only [he,hd,hr.2]
  · have he := mul_le_mul_of_nonpos_left (show (2:ℤ) ≤ t by omega) (le_of_not_ge h)
    linarith only [he,hd,hr.1]

theorem roof_total {l h : Dir} {u v : ℤ} {i j r : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (rl : roof l i j r) (rh : roof h i j r) :
    mass r u v (u*i+v*j) = total r := by
  rw [← total_eq]
  unfold mass
  congr 1
  ext p
  simp only [mem_filter,zero_mul,zero_add,le_refl,and_true]
  constructor
  · exact And.left
  · intro hp
    obtain ⟨⟨hp₁,hp₂⟩, hk,ht⟩ := (show (p.1 < r+1 ∧ p.2 < r+1) ∧
      1 ≤ p.2 ∧ p.2+1 ≤ p.1 by simpa [entries] using hp)
    exact ⟨hp,location hd hl hh (roof_safe rl (by omega) hk (by omega))
      (roof_safe rh (by omega) hk (by omega))⟩

def enough (l h : Dir) (i j : ℕ) : ℕ → ℕ → Bool
  | 0, need => need == 0
  | r+1, need =>
    if need = 0 then true else
    if roof l i j (r+1) && roof h i j (r+1) then decide (need ≤ total (r+1)) else
    let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
    enough l h i j r (need-val (r+1) k)

theorem enough_sound (valid : ∀ r k, r ≤ 250 → k ≤ r → val r k = rowPrefix r k)
    {l h : Dir} {u v : ℤ} {i j : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v) (r need : ℕ)
    (hr : r ≤ 250) (H : enough l h i j r need) :
    need ≤ mass r u v (u*i+v*j) := by
  induction r generalizing need with
  | zero => simp [enough] at H; omega
  | succ r ih =>
    simp only [enough] at H
    split at H
    · omega
    split at H
    next hr' =>
      obtain ⟨rl,rh⟩ := Bool.and_eq_true_iff.mp hr'
      rw [roof_total hd hl hh rl rh]
      exact of_decide_eq_true H
    next =>
      let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
      have hk : k ≤ r := min_le_left .. 
      have HL : k ≤ cap l i j (r+1) := (min_le_right ..).trans (min_le_left ..)
      have HH : k ≤ cap h i j (r+1) := (min_le_right ..).trans (min_le_right ..)
      have ha := ih (need-val (r+1) k) (by omega) H
      rw [valid _ _ hr (by omega)] at ha
      have hb : rowPrefix (r+1) k ≤ row (r+1) u v (u*i+v*j) :=
        rowPrefix_le_row (by omega) fun x hx hxk => location hd hl hh
          (cap_safe _ _ _ _ _ hx (hxk.trans HL)) (cap_safe _ _ _ _ _ hx (hxk.trans HH))
      rw [mass_succ]
      omega


def target (n : ℕ) := total n / 2 + 1

def good (n : ℕ) (l h : Dir) (i j : ℕ) : Bool :=
  decide (0 < det l h) && decide (j ≤ i) &&
    enough l h i j n (target n) &&
    enough h.mirror l.mirror i (i-j) n (target n)

theorem mass_mono (n : ℕ) (u v : ℤ) {s t : ℤ} (hst : s ≤ t) :
    mass n u v s ≤ mass n u v t := by
  unfold mass
  apply sum_le_sum_of_subset
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,h.trans hst⟩

theorem good_sound (valid : ∀ r k, r ≤ 250 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 250) (l h : Dir) (i j : ℕ) (u v d : ℤ)
    (hl : loOk l u v) (hh : hiOk h u v) (H : good n l h i j) :
    2*mass n u v d ≠ total n := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨hdet,hji⟩,H₁⟩,H₂⟩ := H
  by_cases hs : u*(i:ℤ)+v*j ≤ d
  · have hle := (enough_sound valid hdet hl hh n _ hn H₁).trans (mass_mono _ _ _ hs)
    unfold target at hle
    omega
  · let u' := -u-v
    have hd' : 0 < det h.mirror l.mirror := by
      dsimp [det,Dir.mirror] at hdet ⊢
      linarith
    have hl' : loOk h.mirror u' v := by
      dsimp [hiOk,loOk,Dir.mirror,u'] at hh ⊢
      linarith
    have hh' : hiOk l.mirror u' v := by
      dsimp [hiOk,loOk,Dir.mirror,u'] at hl ⊢
      linarith
    have ht : u'*(i:ℤ)+v*((i-j:ℕ):ℤ) ≤ -d-1 := by
      rw [Nat.cast_sub hji]
      dsimp [u']
      linarith
    have hle := (enough_sound valid hd' hl' hh' n _ hn H₂).trans (mass_mono _ _ _ ht)
    have hr := reflect_mass n (-u) (-v) (-d-1)
    have hm : mass n u' v (-d-1) = mass n (-u) (-v) (-d-1) := by
      simpa [u',sub_eq_add_neg] using hr
    rw [hm] at hle
    have hc := complement n u v d
    unfold target at hle
    omega

abbrev Point := ℕ × ℕ

/-- The slope at which consecutive pivots exchange order. The last cone
ends at the horizontal normal. The subsequent check verifies each endpoint. -/
def boundary (p : Point) : List Point → Dir
  | [] => ⟨1, 0⟩
  | q :: _ => ⟨Nat.dist p.2 q.2, Nat.dist p.1 q.1⟩

def coverPoints (n : ℕ) : List Point → Dir → Bool
  | [], l => decide (l.a = 1 ∧ l.b = 0)
  | p :: ps, l =>
    let h := boundary p ps
    good n l h p.1 p.2 && coverPoints n ps h

theorem coverPoints_sound (valid : ∀ r k, r ≤ 250 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 250) (ps : List Point) (l : Dir) (u v d : ℤ)
    (hl : loOk l u v) (edge : l.b = 0 → l.a*v < u*l.b) (hv : 0 ≤ v)
    (H : coverPoints n ps l) : 2*mass n u v d ≠ total n := by
  induction ps generalizing l with
  | nil =>
    obtain ⟨ha,hb⟩ := of_decide_eq_true H
    have he := edge hb
    simp [ha,hb] at he
    omega
  | cons p ps ih =>
    obtain ⟨H₁,H₂⟩ := Bool.and_eq_true_iff.mp H
    by_cases hh : hiOk (boundary p ps) u v
    · exact good_sound valid n hn _ _ _ _ u v d hl hh H₁
    · exact ih _ (le_of_not_ge hh) (fun _ => lt_of_not_ge hh) H₂


theorem solved_size (valid : ∀ r k, r ≤ 250 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 250) (ps : List Point) (H : coverPoints n ps ⟨-1,2⟩)
    (u v d : ℤ) :
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2),
      p.1.choose p.2) ≠ mass n u v d := by
  have norm (a b t : ℤ) (hb : 0 ≤ b) (ha : 0 ≤ 2*a+b) : 2*mass n a b t ≠ total n :=
    coverPoints_sound valid n hn ps ⟨-1,2⟩ a b t (by dsimp [loOk]; omega) (by simp) hb H
  have upper (a b t : ℤ) (hb : 0 ≤ b) : 2*mass n a b t ≠ total n := by
    by_cases ha : 0 ≤ 2*a+b
    · exact norm a b t hb ha
    · have h := norm (-a-b) b (-t-1) hb (by omega)
      have hr : mass n (-a-b) b (-t-1) = mass n (-a) (-b) (-t-1) := by
        simpa [sub_eq_add_neg] using reflect_mass n (-a) (-b) (-t-1)
      rw [hr] at h
      have hc := complement n a b t
      omega
  have hb : 2*mass n u v d ≠ total n := by
    by_cases hv : 0 ≤ v
    · exact upper u v d hv
    · have hu := upper (-u) (-v) (-d-1) (by omega)
      have hc := complement n u v d
      omega
  have hf : (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2) =
      (entries n).filter (fun p => (-u)*(p.1:ℤ)+(-v)*p.2 ≤ -d-1) := by
    apply filter_congr
    intro p _
    simp only [neg_mul]
    omega
  rw [hf]
  change mass n (-u) (-v) (-d-1) ≠ mass n u v d
  have hc := complement n u v d
  omega


/-- Read `k` explicit pivots, each given by two nibbles: the row below the
last one and the column offset from the current penultimate column. -/
def rd (n : ℕ) : ℕ → ℕ → ℕ → List Point × ℕ × ℕ
  | 0, c, z => ([], c, z)
  | k+1, c, z =>
    let a := z % 16
    let d := z / 16 % 16
    let (ps, e, w) := rd n k (if a = 1 then c + d else c) (z / 256)
    ((n - a % 9, c + d + a / 9 * 16) :: ps, e, w)

/-- Visit the final row in descending column order. A nibble 1 introduces
a special step: a nibble k > 9 is one pivot on row n + 8 - k whose offset is
the next nibble, 3 < k ≤ 9 is one pivot on the penultimate row at offset
k - 4, otherwise k explicit pivots follow. A larger nibble is a run of
default steps in which the penultimate column increases by one. The last
step is fixed. -/
def pv (n : ℕ) : ℕ → ℕ → ℕ → List Point
  | 0, _, _ => []
  | 1, _, _ => [(n-1,n-2),(n,1)].drop (3-n)
  | j+1, c, z =>
    if z % 16 = 1 then
      let k := z / 16 % 16
      let (ps, e, w) :=
        if 9 < k then ([(n+8-k, c + z / 256 % 16)], c, z / 4096) else
        if 3 < k then ([(n-1, c+k-4)], c+k-4, z / 256) else rd n k c (z / 256)
      ps ++ (n, j+1) :: pv n j e w
    else (n-1, c+1) :: (n, j+1) :: pv n j (c+1) (z-1)

/-- Little-endian pivot instructions for each triangle size. -/
def instructions (n : ℕ) : ℕ :=
  List.getD [
    0, 0, 0, 0, 1, 0, 106753, 418,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 398241, 0, 398241,
    398498, 398241, 6685673591073, 1902777249, 6681378623777, 1901728673, 0x613a112551131, 1901729201,
    8897583256225, 402609, 418244072097, 1903830193, 418244072097, 406705, 6739176067745, 406177,
    410273, 406177, 410273, 406177, 410273, 410273, 410273, 410273,
    414369, 410273, 414369, 410273, 414369, 414369, 414369, 414369,
    414369, 414369, 418465, 414369, 418465, 418465, 418465, 418465,
    418465, 418465, 422561, 418465, 422561, 418465, 422561, 422561,
    422561, 422561, 426657, 422561, 426657, 422561, 426657, 426657,
    426657, 435426042529, 435424993953, 435426042529, 439719961249, 435426042529, 0x65718a15a22a1, 439721009825,
    0x65718a15a2652221, 0x66616a173112101962231, 0x6571db15a2652221, 0x65719a1ab173112101752231, 0x66717a15a2652221, 0x65819a16a14a1015421, 0x66717a15a2762221, 0x65819a16a14a1015421,
    0x6581ba17a15a23b1, 0x66819a16a14a1015421, 0x6581aa17a19b23b1, 0x6661616a14a1015421, 0x66719a111c3219b23b1, 0x6661616a14a1015421, 439756727217, 0x6571ba1616a14a1015421,
    439756727217, 0x6671aa1616a14a1018621, 439752467377, 0x6662616a14a1016521, 444047434673, 0x6662616a14a1016521, 0x6671ca34a23b1, 0x666311a3214a1016521,
    439769244593, 0x67644a1013321, 439769244593, 0x67644a1013321, 439769244593, 0x6671da44a1013321, 444064211889, 0x66654a1013321,
    444064211889, 0x67654a1013321, 444064211889, 0x67654a1013321, 0x6671ea44a23b1, 0x67654a1013321, 444080989105, 0x67654a1013321,
    444080989105, 0x67654a1013321, 0x67654a1b511213b1, 0x68657b1013321, 0x67654a18411213b1, 0x67667b1013321, 0x68654a18411213b1, 0x67667b1013321,
    0x68654a15311213b1, 0x67667b1013321, 0x68654a15311213b1, 0x68667b1013321, 0x67664a15311213b1, 0x68667b1013321, 0x67664a15311213b1, 0x68667b1013321,
    0x686601b4215311213b1, 0x6866ac1013321, 0x686601e5215311213b1, 0x6867ac1013321, 0x68660173215311213b1, 0x6867cd1013321, 0x68660173215311213b1, 0x68679c1013321,
    0x69660173215311213b1, 0x68679c1013321, 0x68670173215311213b1, 0x69676b1013321, 0x68670173215311213b1, 0x69676b1013321, 0x68670173215311213b1, 0x69676b1013321,
    0x69670173215311213b1, 0x68686b1013321, 0x696701a4215311213b1, 0x68686b1013321, 0x696701a421a511213b1, 0x69686b1013321, 0x696701d521c611213b1, 0x69686b1013321,
    0x6a67417411213b1, 0x69686b1013321, 0x6968417411213b1, 0x69686b1013321, 0x6965618a2417411213b1, 0x6a686b1013321, 0x6965618a2417411213b1, 0x6a64619a13d11226b1013321,
    0x6965618a2417411213b1, 0x696571aa17a26b1013321, 0x6a65618a2417411213b1, 0x696571aa17a26b1013321, 0x6a6471ba18a241229511313b1, 0x6a6571aa17a26b1013321, 0x6a6471ba18a241229511313b1, 0x6a6571aa17a26b1013321,
    0x696571ba18a24122b611313b1, 0x6a65711c117a26b1013321, 0x6a6571ba18a1b311223a13b1, 0x6a6481da19a17a232b521013321, 0x6a6571aa1fb1b311223a13b1, 0x6a6481da19a17a23a1013321, 0x6a6571aa17a10d11223a13b1, 0x6a65816c119a17a23a1013321,
    0x6a6581ba18a16a23a13b1, 0x6a6581ca19a17a23a1013321, 0x6b6491fa1ba18a16a23a13b1, 0x6a6581ca19a17a23a1013321, 0x6b6491fa1ba18a16a23a13b1, 0x6a6581ca19a17a23a1013321, 0x6a6571ca1618a16a23a13b1, 0x6b6561619a1db23a1013321,
    0x6a6571ca1618a16a23a13b1, 0x6b6561619a1db23a1013321, 0x6b6571ca1618a16a23a13b1, 0x6b6471ea3cb23a1013321, 0x6b6562618a16a23a13b1, 0x6a6571ea3cb23a1013321, 0x6b6562618a16a23a13b1, 0x6b6571da36a23a1013321,
    0x6b6562618a16a23a13b1, 0x6b6571da36a23a1013321, 0x6b6562618a16a23a1873321, 0x6b65646a23a1013321, 0x6c6471fa2618a16a23a1873321, 0x6b65646a23a1013321, 0x6b6571ea2618a16a23a1873321, 0x6c65646a23a1013321,
    0x6b6571ea311e3216a23a1983321, 0x6c65646a23a1013321, 0x6b656411e3216a23a14c1, 0x6c65646a23a1013321, 0x6c65656a23a14c1, 0x6b66646a23a1013321, 0x6c65656a23a14c1, 0x6b6571fa46a1e411213a1013321,
    0x6c65656a23a14c1, 0x6c65656a19311213a1013321, 0x6c65656a23a14c1, 0x6c65656a19311213a1013321, 0x6c66656a23a14c1, 0x6c65656a19311213a1017621, 0x6c66656a23a14c1, 0x6c65656a19311213a1017621,
    0x6c65711b15bb23a14c1, 0x6d65656a19311213a1017621, 0x6c6566bb23a14c1, 0x6c66656a19311213a1017621, 0x6d6566bb23a14c1, 0x6c66656a19311213a1017621, 0x6d6566bb23a14c1, 0x6c66656a1d411213a1017621,
    0x6d6566bb23a14c1, 0x6d66656a1d411213a1017621, 0x6c66660d123a14c1] n 0

def sizeCheck (n : ℕ) : Bool :=
  coverPoints n (if n < 8 then pv n (n/2) (n/2-1) (instructions n) else
    let o := List.replicate (n%2) (n-1,n/2)
    o ++ (n,n/2) :: ((n+3)/2,(n+1)/2) :: o ++ (n,n/2-1) :: pv n (n/2-2) ((n-1)/2) (instructions n)) ⟨-1,2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sizes (n : ℕ) (h : 2 ≤ n) (hn : n ≤ 250) : sizeCheck n = true := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem weights_correct (r k : ℕ) (hr : r ≤ 250) (hk : k ≤ r) : val r k = rowPrefix r k :=
  valid_of_checks (by decide +kernel) (by decide +kernel) r k hr (by omega)

end PascalCut

theorem OMA.solution : OMA.R_mse_4815847_R1.H1 := by
  intro n h₂ hn u v d _ _ _
  exact PascalCut.solved_size PascalCut.weights_correct n hn _ (PascalCut.sizes n h₂ hn) u v d
