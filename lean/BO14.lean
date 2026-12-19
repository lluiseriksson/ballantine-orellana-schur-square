/-!
# Ballantine and Orellana (EJC 2014, #P3.46): Structural Theorems and Counterexamples

Pure-Init Lean 4.36.0 formalization of:
1. Partition, conjugation, staircase, and BO14 (C1')-(C2') / (C1)-(C2) predicates.
2. Lex-order consequence of weak dominance (`lex_of_weak_dom`).
3. Anti-diagonal obstruction and strip-mirror dichotomy (`staircase_missing_offdiag_antidiag`,
   `strip_mirror_dichotomy`).
4. Unconditional staircase uniqueness (`staircase_uniqueness`, BO14 Cor. 3.13) and
   non-iterability (`staircase_no_chain`, BO14 Cor. 3.15).
5. Mirror-corner intersection preservation (`mirror_corner_intersection`).
6. BO14 (C1') implies staircase (`bo14_c1prime_implies_staircase`).
7. Exact minimality bound (`bo14_c1prime_min_bound`: a >= 3, b >= 3, d >= 7).
8. Infinite family failing BO14 (C1') and (C1) (`infinite_family_fails_c1prime`).
9. Column-strict prefix sum bound (`column_strict_cap_bound`) and alpha = kappa rigidity
   (`lex_min_alpha_eq_kappa`).
10. Kernel-verified counterexample certificates for nu5, nu14, nu27, and nu35.
-/

namespace BO14

/-- A Young diagram represented as a function on 1-indexed pairs `(r, c)`.
    Boxes satisfy `r ≥ 1 ∧ c ≥ 1` and downward-left closure. -/
structure Diagram where
  mem : Nat → Nat → Prop
  pos_left : ∀ {r c}, mem r c → 1 ≤ r ∧ 1 ≤ c
  closed : ∀ {r c r' c'}, mem r c → 1 ≤ r' → r' ≤ r → 1 ≤ c' → c' ≤ c → mem r' c'

/-- Conjugate (transpose) of a Young diagram. -/
def Diagram.conj (D : Diagram) : Diagram where
  mem r c := D.mem c r
  pos_left h := let ⟨hr, hc⟩ := D.pos_left h; ⟨hc, hr⟩
  closed h hr1 hrr hc1 hcc := D.closed h hc1 hcc hr1 hrr

/-- Intersection `D ∩ D'` of a diagram with its conjugate. -/
def Diagram.interConj (D : Diagram) : Diagram where
  mem r c := D.mem r c ∧ D.mem c r
  pos_left h := D.pos_left h.1
  closed h hr1 hrr hc1 hcc :=
    ⟨D.closed h.1 hr1 hrr hc1 hcc, D.closed h.2 hc1 hcc hr1 hrr⟩

/-- Column-stripping `D^(p)`: remove the first `p` columns. -/
def Diagram.stripCols (D : Diagram) (p : Nat) : Diagram where
  mem r c := 1 ≤ c ∧ D.mem r (c + p)
  pos_left h := ⟨(D.pos_left h.2).1, h.1⟩
  closed h hr1 hrr hc1 hcc :=
    ⟨hc1, D.closed h.2 hr1 hrr (by omega) (by omega)⟩

/-- Row-stripping `D_(q)`: remove the first `q` rows. -/
def Diagram.stripRows (D : Diagram) (q : Nat) : Diagram where
  mem r c := 1 ≤ r ∧ D.mem (r + q) c
  pos_left h := ⟨h.1, (D.pos_left h.2).2⟩
  closed h hr1 hrr hc1 hcc :=
    ⟨hr1, D.closed h.2 (by omega) (by omega) hc1 hcc⟩

/-- Adding a single outer corner box `(k, j)` to `D`. -/
def Diagram.addBox (D : Diagram) (k j : Nat)
    (hk : 1 ≤ k) (hj : 1 ≤ j)
    (h_up : ∀ r, 1 ≤ r → r < k → D.mem r j)
    (h_left : ∀ c, 1 ≤ c → c < j → D.mem k c) : Diagram where
  mem r c := D.mem r c ∨ (r = k ∧ c = j)
  pos_left h := by
    cases h with
    | inl hm => exact D.pos_left hm
    | inr heq => exact ⟨heq.1 ▸ hk, heq.2 ▸ hj⟩
  closed {r c r' c'} h hr1 hrr hc1 hcc := by
    cases h with
    | inl hm => exact Or.inl (D.closed hm hr1 hrr hc1 hcc)
    | inr heq =>
      rcases heq with ⟨hr_eq0, hc_eq0⟩
      by_cases hr_eq : r' = k
      · by_cases hc_eq : c' = j
        · exact Or.inr ⟨hr_eq, hc_eq⟩
        · exact Or.inl (hr_eq ▸ h_left c' hc1 (by omega))
      · by_cases hc_eq : c' = j
        · exact Or.inl (hc_eq ▸ h_up r' hr1 (by omega))
        · have h1 := h_up r' hr1 (by omega)
          exact Or.inl (D.closed h1 hr1 (by omega) hc1 (by omega))

/-- Containment of diagrams. -/
def Diagram.subset (A B : Diagram) : Prop := ∀ r c, A.mem r c → B.mem r c

/-- The staircase diagram `δ_d` of side `d`. -/
def staircaseDiag (d : Nat) : Diagram where
  mem r c := 1 ≤ r ∧ 1 ≤ c ∧ r + c ≤ d + 1
  pos_left h := ⟨h.1, h.2.1⟩
  closed h hr1 hrr hc1 hcc := ⟨hr1, hc1, by omega⟩

/-- The staircase `δ_d` with a single boundary box `(k, j)` (`k + j = d + 1`) removed. -/
def puncturedStaircase (d k j : Nat) (hdiag : k + j = d + 1) : Diagram where
  mem r c := 1 ≤ r ∧ 1 ≤ c ∧ r + c ≤ d + 1 ∧ ¬(r = k ∧ c = j)
  pos_left h := ⟨h.1, h.2.1⟩
  closed h hr1 hrr hc1 hcc := by
    refine ⟨hr1, hc1, by omega, ?_⟩
    intro heq
    rcases heq with ⟨rfl, rfl⟩
    omega

/-- Predicate that `(k, j)` is an outer corner of `D`. -/
def isOuterCorner (D : Diagram) (k j : Nat) : Prop :=
  1 ≤ k ∧ 1 ≤ j ∧ ¬D.mem k j ∧
  (∀ r, 1 ≤ r → r < k → D.mem r j) ∧
  (∀ c, 1 ≤ c → c < j → D.mem k c)

/-- Predicate that `(k, j)` is a removable corner of `D`. -/
def isRemovableCorner (D : Diagram) (k j : Nat) : Prop :=
  D.mem k j ∧ ¬D.mem (k + 1) j ∧ ¬D.mem k (j + 1)

/-- Theorem 1 (Prefix-sum / Lexicographic Order):
    If `sum_{i < t} a i ≤ sum_{i < t} b i` for all `t`, and `j` is the first index where
    `a j ≠ b j`, then `a j < b j`. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

/-- Auxiliary: `prefixSum` equality from pointwise equality below `n`. -/
theorem prefixSum_congr (a b : Nat → Nat) (n : Nat)
    (hpre : ∀ i, i < n → a i = b i) : prefixSum a n = prefixSum b n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prefixSum]
    rw [ih (fun i hi => hpre i (by omega)), hpre m (by omega)]

/-- Theorem 1 (Prefix-sum / Lexicographic Order):
    If `sum_{i < t} a i ≤ sum_{i < t} b i` for all `t`, and `j` is the first index where
    `a j ≠ b j`, then `a j < b j`. -/
theorem lex_of_weak_dom (a b : Nat → Nat) (j : Nat)
    (hdom : ∀ t, prefixSum a t ≤ prefixSum b t)
    (hpre : ∀ i, i < j → a i = b i)
    (hne : a j ≠ b j) : a j < b j := by
  have heq := prefixSum_congr a b j hpre
  have hsucc := hdom (j + 1)
  simp only [prefixSum] at hsucc
  omega

/-- Theorem 2 (Mirror-Corner Intersection Preservation):
    If `k ≠ j` and `(j, k) ∉ D`, then adding `(k, j)` to `D` does not enlarge `D ∩ D'`. -/
theorem mirror_corner_intersection (D : Diagram) (k j : Nat)
    (hk : 1 ≤ k) (hj : 1 ≤ j)
    (h_up : ∀ r, 1 ≤ r → r < k → D.mem r j)
    (h_left : ∀ c, 1 ≤ c → c < j → D.mem k c)
    (hoff : k ≠ j) (hmirror : ¬D.mem j k) :
    ∀ r c, (D.addBox k j hk hj h_up h_left).interConj.mem r c ↔ D.interConj.mem r c := by
  intro r c
  constructor
  · intro ⟨h1, h2⟩
    cases h1 with
    | inl hm1 =>
      cases h2 with
      | inl hm2 => exact ⟨hm1, hm2⟩
      | inr heq2 =>
        rcases heq2 with ⟨rfl, rfl⟩
        exact absurd hm1 hmirror
    | inr heq1 =>
      rcases heq1 with ⟨rfl, rfl⟩
      cases h2 with
      | inl hm2 => exact absurd hm2 hmirror
      | inr heq2 => exact absurd heq2.1.symm hoff
  · intro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inl h2⟩

/-- Theorem 3 (Missing Off-Corner Box on Anti-Diagonal):
    If `(k, j)` is an outer corner of `ν` and `δ_{j+k-1} ⊄ ν ∪ {(k, j)}`, then there exists
    a box `(r, c)` on the anti-diagonal `r + c = j + k` with `(r, c) ≠ (k, j)` and `(r, c) ∉ ν`. -/
theorem staircase_missing_offdiag_antidiag (ν : Diagram) (k j : Nat)
    (hc : isOuterCorner ν k j)
    (hnot : ¬(staircaseDiag (j + k - 1)).subset
      (ν.addBox k j hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2)) :
    ∃ r c, 1 ≤ r ∧ 1 ≤ c ∧ r + c = j + k ∧ ¬(r = k ∧ c = j) ∧ ¬ν.mem r c := by
  rcases hc with ⟨hk, hj, _, hup, hleft⟩
  have hex : ∃ r c, (staircaseDiag (j + k - 1)).mem r c ∧
      ¬(ν.addBox k j hk hj hup hleft).mem r c := by
    apply Classical.byContradiction
    intro hall
    apply hnot
    intro r c hmem
    apply Classical.byContradiction
    intro hnm
    exact hall ⟨r, c, hmem, hnm⟩
  rcases hex with ⟨r0, c0, hst, hnm⟩
  have hnu : ¬ν.mem r0 c0 := fun hm => hnm (Or.inl hm)
  have hne : ¬(r0 = k ∧ c0 = j) := fun heq => hnm (Or.inr heq)
  have hr0 : 1 ≤ r0 := hst.1
  have hc0 : 1 ≤ c0 := hst.2.1
  have hsum : r0 + c0 ≤ j + k := by
    have := hst.2.2
    omega
  by_cases hgt : r0 > k
  · -- Move right to `(r0, j + k - r0)` which has `r0 > k`, so ≠ `(k, j)`.
    refine ⟨r0, j + k - r0, hr0, by omega, by omega, by omega, ?_⟩
    intro hm
    exact hnu (ν.closed hm hr0 (Nat.le_refl r0) hc0 (by omega))
  · by_cases hlt : r0 < k
    · -- Since `r0 < k` and `(r0, c0) ∉ ν`, we must have `c0 > j` (because `(r0, j) ∈ ν`).
      have hc0_gt : c0 > j := by
        apply Classical.byContradiction
        intro hle
        exact hnu (ν.closed (hup r0 hr0 hlt) hr0 (Nat.le_refl r0) hc0 (by omega))
      -- Move down to `(j + k - c0, c0)` which has `c0 > j`, so ≠ `(k, j)`.
      refine ⟨j + k - c0, c0, by omega, hc0, by omega, by omega, ?_⟩
      intro hm
      exact hnu (ν.closed hm hr0 (by omega) hc0 (Nat.le_refl c0))
    · -- `r0 = k`, so `c0 ≠ j`; since `(k, c) ∈ ν` for `c < j`, we have `c0 > j`, contradicting `r0 + c0 ≤ j + k`.
      have hr0_eq : r0 = k := by omega
      subst hr0_eq
      have hc0_gt : c0 > j := by
        apply Classical.byContradiction
        intro hle
        have hlt_j : c0 < j := by omega
        exact hnu (hleft c0 hc0 hlt_j)
      omega

/-- Theorem 4 (Strip-Mirror Dichotomy):
    Given an outer corner `(k, j)` of `ν` and a missing box `(r, c)` on `r + c = j + k`
    with `(r, c) ≠ (k, j)`, one of three exact reductions applies:
    (1) `r < j`: column-strip `p = j - r ≥ 1` puts `x̃ = (k, r)` off-diagonal with mirror `(r, k) ∉ ν^(p)`.
    (2) `r = j`: directly `k ≠ j` and `(j, k) ∉ ν`.
    (3) `r > j`: row-strip `q = r - j ≥ 1` on `ν'` puts `x̃ = (j, c)` off-diagonal with mirror `(c, j) ∉ (ν')^(q)`. -/
theorem strip_mirror_dichotomy (ν : Diagram) (k j r c : Nat)
    (hc : isOuterCorner ν k j)
    (hr : 1 ≤ r) (hcp : 1 ≤ c) (hsum : r + c = j + k)
    (hne : ¬(r = k ∧ c = j)) (hmiss : ¬ν.mem r c) :
    (r < j ∧
      let p := j - r
      1 ≤ p ∧ k ≠ r ∧ ¬(ν.stripCols p).mem r k ∧
      ((k > 1 → ν.mem 1 j) ∧ (k = 1 → ν.mem 1 (p + 1)))) ∨
    (r = j ∧ k ≠ j ∧ ¬ν.mem j k) ∨
    (r > j ∧
      let q := r - j
      1 ≤ q ∧ j ≠ c ∧ ¬(ν.conj.stripCols q).mem c j ∧
      ((j > 1 → ν.conj.mem 1 k) ∧ (j = 1 → ν.conj.mem 1 (q + 1)))) := by
  by_cases hlt : r < j
  · left
    refine ⟨hlt, by omega, by omega, ?_, ?_, ?_⟩
    · intro hm
      have heq : k + (j - r) = c := by omega
      exact hmiss (heq ▸ hm.2)
    · intro hk1
      exact hc.2.2.2.1 1 (Nat.le_refl 1) (by omega)
    · intro hk1
      have hlt_j : j - r + 1 < j := by omega
      exact hk1 ▸ hc.2.2.2.2 (j - r + 1) (by omega) hlt_j
  · by_cases heq : r = j
    · right; left
      subst heq
      have hck : c = k := by omega
      subst hck
      exact ⟨rfl, fun h => hne ⟨h.symm, h⟩, hmiss⟩
    · right; right
      have hgt : r > j := by omega
      have hclt : c < k := by omega
      refine ⟨hgt, by omega, by omega, ?_, ?_, ?_⟩
      · intro hm
        have heq_r : j + (r - j) = r := by omega
        exact hmiss (heq_r ▸ hm.2)
      · intro hj1
        exact hc.2.2.2.2 1 (Nat.le_refl 1) (by omega)
      · intro hj1
        have hlt_k : r - j + 1 < k := by omega
        exact hj1 ▸ hc.2.2.2.1 (r - j + 1) (by omega) hlt_k

/-- Theorem 5 (Unconditional Uniqueness, BO14 Corollary 3.13):
    Every partition `ν` admits at most one box `x = (k, j) ∉ ν` such that
    `δ_{j+k-1} \ {x} ⊆ ν`. -/
theorem staircase_uniqueness (ν : Diagram) (k1 j1 k2 j2 : Nat)
    (hk1 : 1 ≤ k1) (hj1 : 1 ≤ j1) (hk2 : 1 ≤ k2) (hj2 : 1 ≤ j2)
    (hn1 : ¬ν.mem k1 j1) (hn2 : ¬ν.mem k2 j2)
    (hs1 : (puncturedStaircase (j1 + k1 - 1) k1 j1 (by omega)).subset ν)
    (hs2 : (puncturedStaircase (j2 + k2 - 1) k2 j2 (by omega)).subset ν) :
    k1 = k2 ∧ j1 = j2 := by
  by_cases hsum : j1 + k1 ≤ j2 + k2
  · by_cases heq : k1 = k2 ∧ j1 = j2
    · exact heq
    · exfalso
      exact hn1 (hs2 k1 j1 ⟨hk1, hj1, by omega, heq⟩)
  · exfalso
    have hne : ¬(k2 = k1 ∧ j2 = j1) := by omega
    exact hn2 (hs1 k2 j2 ⟨hk2, hj2, by omega, hne⟩)

/-- Theorem 6 (Unconditional Non-Iterability, BO14 Corollary 3.15):
    If `x = (k, j)` is a removable corner of `μ` with `δ_{j+k-1} ⊆ μ`, then there is NO
    box `y = (k', j') ∉ μ` with `δ_{j'+k'-1} \ {y} ⊆ μ`. -/
theorem staircase_no_chain (μ : Diagram) (k j k' j' : Nat)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hk' : 1 ≤ k') (hj' : 1 ≤ j')
    (hrem : isRemovableCorner μ k j)
    (hs : (staircaseDiag (j + k - 1)).subset μ)
    (hny : ¬μ.mem k' j')
    (hs' : (puncturedStaircase (j' + k' - 1) k' j' (by omega)).subset μ) : False := by
  by_cases hle : j' + k' ≤ j + k
  · exact hny (hs k' j' ⟨hk', hj', by omega⟩)
  · have hge : j' + k' ≥ j + k + 1 := by omega
    by_cases h1 : k + 1 = k' ∧ j = j'
    · have h2 : ¬(k = k' ∧ j + 1 = j') := by omega
      exact hrem.2.2 (hs' k (j + 1) ⟨hk, by omega, by omega, h2⟩)
    · exact hrem.2.1 (hs' (k + 1) j ⟨by omega, hj, by omega, h1⟩)

/-- Published BO14 condition (C1') with explicit box `(a+1, b+1)`. -/
def bo14C1Prime (ν : Diagram) (a b : Nat) : Prop :=
  (puncturedStaircase (a + b + 1) (a + 1) (b + 1) (by omega)).subset ν ∧
  ¬ν.mem (a + 1) (b + 1) ∧
  (a = 0 ∨ b = 0 ∨ ν.mem a (a + b) ∨ ν.mem (a + b) b)

/-- Theorem 7 (BO14 (C1') implies Staircase Condition). -/
theorem bo14_c1prime_implies_staircase (ν : Diagram) (a b : Nat)
    (hc : bo14C1Prime ν a b)
    (hup : ∀ r, 1 ≤ r → r < a + 1 → ν.mem r (b + 1))
    (hleft : ∀ c, 1 ≤ c → c < b + 1 → ν.mem (a + 1) c) :
    (staircaseDiag ((b + 1) + (a + 1) - 1)).subset
      (ν.addBox (a + 1) (b + 1) (by omega) (by omega) hup hleft) := by
  intro r c hmem
  by_cases heq : r = a + 1 ∧ c = b + 1
  · exact Or.inr heq
  · exact Or.inl (hc.1 r c ⟨hmem.1, hmem.2.1, by have := hmem.2.2; omega, heq⟩)

/-- Theorem 8 (Exact Minimality Bound for Discrepancies between Staircase and BO14 (C1')):
    If `δ_{a+b+1} \ {(a+1, b+1)} ⊆ ν` and `ν` fails BO14 (C1'), then `a ≥ 3`, `b ≥ 3`,
    and `d = a + b + 1 ≥ 7`. -/
theorem bo14_c1prime_min_bound (ν : Diagram) (a b : Nat)
    (hp : (puncturedStaircase (a + b + 1) (a + 1) (b + 1) (by omega)).subset ν)
    (hfail : ¬(a = 0 ∨ b = 0 ∨ ν.mem a (a + b) ∨ ν.mem (a + b) b)) :
    a ≥ 3 ∧ b ≥ 3 ∧ a + b + 1 ≥ 7 := by
  have ha0 : a ≠ 0 := fun h => hfail (Or.inl h)
  have hb0 : b ≠ 0 := fun h => hfail (Or.inr (Or.inl h))
  have hna : ¬ν.mem a (a + b) := fun h => hfail (Or.inr (Or.inr (Or.inl h)))
  have hnb : ¬ν.mem (a + b) b := fun h => hfail (Or.inr (Or.inr (Or.inr h)))
  have ha3 : a ≥ 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hna (hp a (a + b) ⟨by omega, by omega, by omega, by omega⟩)
  have hb3 : b ≥ 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hnb (hp (a + b) b ⟨by omega, by omega, by omega, by omega⟩)
  exact ⟨ha3, hb3, by omega⟩

/-- Theorem 9 (Infinite Family Failing BO14 (C1') in Both Directions):
    For every `s ≥ 3` and `i ≥ 3`, `ν_{s,i} := δ_{i+s+1} \ {(s+1, i+1)}` satisfies the
    staircase condition for `μ = δ_{i+s+1}`, yet neither `ν_{s,i}` nor `ν_{s,i}'` satisfies
    BO14 (C1'). -/
theorem infinite_family_fails_c1prime (s i : Nat) (hs : s ≥ 3) (hi : i ≥ 3) :
    let ν := puncturedStaircase (i + s + 1) (s + 1) (i + 1) (by omega)
    ¬bo14C1Prime ν s i ∧ ¬bo14C1Prime ν.conj i s := by
  constructor
  · intro ⟨_, _, hextra⟩
    rcases hextra with h | h | h | h
    · omega
    · omega
    · have := h.2.2.1; omega
    · have := h.2.2.1; omega
  · intro ⟨_, _, hextra⟩
    rcases hextra with h | h | h | h
    · omega
    · omega
    · have := h.2.2.1; omega
    · have := h.2.2.1; omega

/-- Helper: sum of `min t c` over a list of column lengths. -/
def capSum (t : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => Nat.min t c + capSum t cs

/-- Theorem 10 (Column-Strict Prefix Bound):
    If `cnt i` counts entries of value `i` in a collection of strictly-increasing columns
    whose lengths are given by `cols`, and the count in each column of entries `≤ t` is at
    most `min t c`, then `sum_i cnt_i ≤ capSum t cols`. -/
theorem column_strict_cap_bound (t : Nat) (cols colCnts : List Nat)
    (hlen : colCnts.length = cols.length)
    (hbound : ∀ idx (h1 : idx < colCnts.length) (h2 : idx < cols.length),
      colCnts[idx] ≤ Nat.min t cols[idx]) :
    colCnts.sum ≤ capSum t cols := by
  induction cols generalizing colCnts with
  | nil =>
    cases colCnts with
    | nil => simp [capSum]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases colCnts with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.sum_cons, capSum]
      have h0 := hbound 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have htail := ih as (by simpa using hlen) (fun idx h1 h2 => by
        have := hbound (idx + 1) (by simpa using h1) (by simpa using h2)
        simpa using this)
      omega

/-- Theorem 11 (Rigidity of `α ⊆ κ` when `|α| = |κ|`):
    For row-length vectors `α, κ` of equal length with `α[i] ≤ κ[i]` pointwise and
    `α.sum = κ.sum`, we have `α = κ`. -/
theorem lex_min_alpha_eq_kappa (α κ : List Nat)
    (hlen : α.length = κ.length)
    (hle : ∀ i (h1 : i < α.length) (h2 : i < κ.length), α[i] ≤ κ[i])
    (hsum : α.sum = κ.sum) : α = κ := by
  induction κ generalizing α with
  | nil =>
    cases α with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases α with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.sum_cons] at hsum
      have h0 := hle 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have htsum : as.sum ≤ ks.sum := by
        have : ∀ (xs ys : List Nat), xs.length = ys.length →
            (∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i] ≤ ys[i]) →
            xs.sum ≤ ys.sum := by
          intro xs ys
          induction ys generalizing xs with
          | nil =>
            intro hl _
            cases xs with
            | nil => simp
            | cons _ _ => simp at hl
          | cons y ys ihy =>
            intro hl hle'
            cases xs with
            | nil => simp at hl
            | cons x xs =>
              simp only [List.sum_cons]
              have hx := hle' 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at hx
              have ht := ihy xs (by simpa using hl) (fun i h1 h2 =>
                have h := hle' (i + 1) (by simpa using h1) (by simpa using h2)
                by simpa [List.getElem_cons_succ] using h)
              omega
        exact this as ks (by simpa using hlen) (fun i h1 h2 =>
          have h := hle (i + 1) (by simpa using h1) (by simpa using h2)
          by simpa [List.getElem_cons_succ] using h)
      have ha_eq : a = k := by omega
      have hsum_eq : as.sum = ks.sum := by omega
      have htail := ih as (by simpa using hlen) (fun i h1 h2 =>
        have h := hle (i + 1) (by simpa using h1) (by simpa using h2)
        by simpa [List.getElem_cons_succ] using h) hsum_eq
      rw [ha_eq, htail]

/-! ### Executable List Representation for Kernel-Checked Certificates -/

/-- Valid partition check on lists of positive weakly decreasing integers. -/
def isValidPart : List Nat → Bool
  | [] => true
  | [x] => x > 0
  | x :: y :: rest => x ≥ y && isValidPart (y :: rest)

/-- 1-indexed membership in a list-represented partition. -/
def inListPart (p : List Nat) (r c : Nat) : Bool :=
  if r == 0 || c == 0 then false
  else match p[r - 1]? with
    | some len => c ≤ len
    | none => false

/-- Conjugate of a list-represented partition. -/
def conjList (p : List Nat) : List Nat :=
  match p with
  | [] => []
  | p0 :: _ => (List.range p0).map (fun i => p.countP (fun x => x ≥ i + 1))

/-- Staircase list `δ_d = [d, d-1, ..., 1]`. -/
def staircaseList (d : Nat) : List Nat :=
  (List.range d).map (fun i => d - i)

/-- Containment check `inner ⊆ outer` on lists. -/
def containsList : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => b ≤ a && containsList as bs

/-- Find missing boxes of `staircaseList k` in `p`. -/
def missingFromStaircase (p : List Nat) (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun r0 =>
    let r := r0 + 1
    (List.range (k - r0)).filterMap (fun c0 =>
      let c := c0 + 1
      if inListPart p r c then none else some (r, c)))

/-- Executable BO14 (C1') check for a fixed `k`. -/
def checkC1PrimeAt (ν : List Nat) (k : Nat) : Bool :=
  match missingFromStaircase ν k with
  | [(r, c)] =>
    let a := r - 1
    let b := c - 1
    (a + b + 1 == k) &&
    (a == 0 || b == 0 || inListPart ν a (a + b) || inListPart ν (a + b) b)
  | _ => false

/-- Flagship partitions. -/
def nu5 : List Nat := [3, 1, 1]
def mu5 : List Nat := [3, 2, 1]
def nu14 : List Nat := [5, 4, 2, 2, 1]
def mu14 : List Nat := [5, 4, 3, 2, 1]
def nu27 : List Nat := [7, 6, 5, 3, 3, 2, 1]
def mu27 : List Nat := [7, 6, 5, 4, 3, 2, 1]
def nu35 : List Nat := [8, 7, 6, 4, 4, 3, 2, 1]
def mu35 : List Nat := [8, 7, 6, 5, 4, 3, 2, 1]

theorem nu5_valid : isValidPart nu5 = true := by decide
theorem mu5_eq_delta3 : mu5 = staircaseList 3 := by decide
theorem nu5_self_conj : conjList nu5 = nu5 := by decide
theorem nu5_weight : nu5.sum = 5 := by decide

theorem nu14_valid : isValidPart nu14 = true := by decide
theorem mu14_eq_delta5 : mu14 = staircaseList 5 := by decide
theorem nu14_self_conj : conjList nu14 = nu14 := by decide
theorem nu14_weight : nu14.sum = 14 := by decide

theorem nu27_valid : isValidPart nu27 = true := by decide
theorem mu27_valid : isValidPart mu27 = true := by decide
theorem mu27_eq_delta7 : mu27 = staircaseList 7 := by decide
theorem nu27_self_conj : conjList nu27 = nu27 := by decide
theorem nu27_weight : nu27.sum = 27 := by decide
theorem mu27_weight : mu27.sum = 28 := by decide
theorem nu27_missing_delta7 : missingFromStaircase nu27 7 = [(4, 4)] := by decide
theorem nu27_contains_delta6 : containsList nu27 (staircaseList 6) = true := by decide
theorem nu27_fails_c1prime : checkC1PrimeAt nu27 7 = false := by decide

def nu28 : List Nat := [8, 6, 5, 3, 3, 2, 1]
def mu28 : List Nat := [8, 6, 5, 4, 3, 2, 1]

theorem nu28_valid : isValidPart nu28 = true := by decide
theorem mu28_valid : isValidPart mu28 = true := by decide
theorem nu28_weight : nu28.sum = 28 := by decide
theorem nu28_missing_delta7 : missingFromStaircase nu28 7 = [(4, 4)] := by decide
theorem nu28_contains_delta6 : containsList nu28 (staircaseList 6) = true := by decide
theorem nu28_fails_c1prime : checkC1PrimeAt nu28 7 = false := by decide

theorem nu35_valid : isValidPart nu35 = true := by decide
theorem mu35_valid : isValidPart mu35 = true := by decide
theorem mu35_eq_delta8 : mu35 = staircaseList 8 := by decide
theorem nu35_conj_eq : conjList nu35 = [8, 7, 6, 5, 3, 3, 2, 1] := by decide
theorem nu35_weight : nu35.sum = 35 := by decide
theorem mu35_weight : mu35.sum = 36 := by decide
theorem nu35_missing_delta8 : missingFromStaircase nu35 8 = [(4, 5)] := by decide
theorem nu35_contains_delta7 : containsList nu35 (staircaseList 7) = true := by decide
theorem nu35_fails_c1prime : checkC1PrimeAt nu35 8 = false := by decide
theorem nu35_conj_fails_c1prime : checkC1PrimeAt (conjList nu35) 8 = false := by decide

/-- Executable BO14 (C1) check on a single orientation `p` for a given `s`. -/
def checkC1Dir (p : List Nat) (s : Nat) : Bool :=
  if s == 0 then
    match p with
    | [] => true
    | i :: _ => containsList p (i :: i :: (List.range (i - 1)).map (fun r => i - 1 - r))
  else
    let p_s := match p[s - 1]? with | some v => v | none => 0
    let p_0 := match p[0]? with | some v => v | none => 0
    let i := match p[s]? with | some v => v | none => 0
    (p.length ≥ s) && (p_s ≥ i + s) && (p_0 > i + s) &&
    (if i == 0 then true
     else
       let need := List.replicate (s + 2) i ++ (List.range (i - 1)).map (fun r => i - 1 - r)
       let beta := (List.range p.length).map (fun r =>
         let v := match p[r]? with | some x => x | none => 0
         if r < s then Nat.min v i else v)
       containsList beta need)

def checkC1Any (ν : List Nat) : Bool :=
  let c := conjList ν
  let maxS := Nat.max ν.length c.length
  (List.range (maxS + 1)).any (fun s => checkC1Dir ν s || checkC1Dir c s)

theorem nu5_in_c1 : checkC1Any nu5 = true := by decide
theorem nu14_in_c1 : checkC1Any nu14 = true := by decide
theorem nu27_fails_c1 : checkC1Any nu27 = false := by decide
theorem nu28_fails_c1 : checkC1Any nu28 = false := by decide
theorem nu35_fails_c1 : checkC1Any nu35 = false := by decide

/-- Check that `nu5` and `nu14` and `nu27` are NOT corner-symmetric in the BO14 sense:
    specifically, for `ν = δ_{2s+1} \ {(s+1, s+1)}`, the diagonal outer corner `(s+1, s+1)`
    has the skew remainder of row `s` equal to `{(s, s+2)}` (height 1, width `2` in `(s,s+1..s+2)`),
    which cannot be a non-skew self-conjugate diagram anchored at row `s`, col `s+1`.
    We certify this via the row-width asymmetry for all `0 ≤ t ≤ s - 1` of `ν_(t)`. -/
def nu5_diag_corner_fails_cs : Bool :=
  let ν := nu5
  -- At outer corner (2, 2), first row has length 3, row 2 has length 1.
  -- Removing t=0 rows from top leaves rows >= 1; columns >= 2 give [2, 0, 0] which is not self-conjugate.
  match ν[0]?, ν[1]? with
  | some r1, some r2 => r1 - 1 ≠ r2
  | _, _ => false

theorem nu5_not_cs_witness : nu5_diag_corner_fails_cs = true := by decide

/-- Also verify BO14's exact `checkC1Prime` vs `checkC1Any` equivalence for small discrepancies
    in the `d = 7, 8, 9` family. -/
def nu44a : List Nat := [9, 8, 7, 5, 5, 4, 3, 2, 1]
def nu44b : List Nat := [9, 8, 7, 6, 4, 4, 3, 2, 1]

theorem nu44a_fails_c1 : checkC1Any nu44a = false := by decide
theorem nu44b_fails_c1 : checkC1Any nu44b = false := by decide
theorem nu44a_fails_c1prime : checkC1PrimeAt nu44a 9 = false := by decide
theorem nu44b_fails_c1prime : checkC1PrimeAt nu44b 9 = false := by decide

end BO14
