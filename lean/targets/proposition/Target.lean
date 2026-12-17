import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-- The complement in the nonnegative integers. -/
def serradillaGaps (U : Set ℕ) : Set ℕ :=
  {n | n ∉ U}

def serradillaLargerGaps (U : Set ℕ) (f : ℕ) : Set ℕ :=
  {n | f < n ∧ n ∈ serradillaGaps U}

/-- Rank is counted down from the largest gap, starting at one. -/
def serradillaIsKthGap (U : Set ℕ) (k f : ℕ) : Prop :=
  f ∈ serradillaGaps U ∧ (serradillaLargerGaps U f).ncard + 1 = k

def serradillaPositiveMembers (U : Set ℕ) : Set ℕ :=
  {n | 0 < n ∧ n ∈ U}

/-- Given genus `g`, the natural domain is `1 ≤ k ≤ g` and `m + k ≤ g + 1`. -/
def serradillaNaturalDomain (g k : ℕ) (U : Set ℕ) : Prop :=
  1 ≤ k ∧ k ≤ g ∧
    ∃ m : ℕ, IsLeast (serradillaPositiveMembers U) m ∧ m + k ≤ g + 1

/-- A raw natural-domain step removes the current least positive member and inserts
the current kth largest gap. The output is a set of naturals, which can fail closure. -/
def serradillaGapSwap (g k : ℕ) (U V : Set ℕ) : Prop :=
  (serradillaGaps U).Finite ∧ (serradillaGaps U).ncard = g ∧ 1 ≤ k ∧ k ≤ g ∧
    ∃ m f : ℕ, IsLeast (serradillaPositiveMembers U) m ∧ m + k ≤ g + 1 ∧
      serradillaIsKthGap U k f ∧ V = (U \ {m}) ∪ {f}

def serradillaIsNumericalSemigroup (U : Set ℕ) : Prop :=
  0 ∈ U ∧ (∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) ∧ (serradillaGaps U).Finite

/-- All states, including the endpoint, are numerical semigroups, and the
endpoint has no further natural-domain swap. -/
def serradillaCompleteOrbit (g k : ℕ) (start : Set ℕ) (steps : ℕ) (last : Set ℕ) : Prop :=
  ∃ orbit : ℕ → Set ℕ,
    orbit 0 = start ∧
    (∀ j < steps, serradillaGapSwap g k (orbit j) (orbit (j + 1))) ∧
    (∀ j ≤ steps, serradillaIsNumericalSemigroup (orbit j)) ∧
    orbit steps = last ∧ (¬ ∃ next, serradillaGapSwap g k last next)

/-- The initial positive members at most `L`, in increasing order. -/
noncomputable def serradillaInitialMembers (U : Set ℕ) (L : ℕ) : List ℕ := by
  classical
  exact ((Finset.Icc 1 L).filter (fun n => n ∈ U)).sort (· ≤ ·)

/-- All initial gaps in decreasing order. -/
noncomputable def serradillaInitialGaps (U : Set ℕ) (h : (serradillaGaps U).Finite) : List ℕ :=
  h.toFinset.sort (· ≥ ·)

/-- The tests use only the initial set and lists. At zero-based position `j`,
the removed prefix has length `j + 1` and the previously inserted prefix has length `j`. -/
def serradillaFiniteTests (U : Set ℕ) (upper members later : List ℕ) : Prop :=
  ∀ j : Fin later.length,
    let b := later.get j
    2 * b ∉ upper ∧
      ∀ a ∈ upper,
        ¬ ((a - b ∈ U ∧ a - b ∉ members.take (j.val + 1)) ∨ a - b ∈ later.take j.val)

/-- Serradilla-Merinero, arXiv:2612.26281v1, §8, Question 8.2, first clause. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (g : ℕ) (S : AddSubmonoid ℕ),
    ∀ h : (serradillaGaps (S : Set ℕ)).Finite,
      (serradillaGaps (S : Set ℕ)).ncard = g → serradillaNaturalDomain g k S →
      let L := g - k + 1
      let gaps := serradillaInitialGaps S h
      let upper := gaps.take (k - 1)
      let members := serradillaInitialMembers S L
      let later := (gaps.drop (k - 1)).filter (fun n => L < n)
      0 < members.length ∧ members.length = later.length ∧
        ∀ (steps : ℕ) (last : Set ℕ),
          serradillaCompleteOrbit g k S steps last ↔
            serradillaFiniteTests S upper members later ∧
              steps = members.length ∧ last = {n | n ∉ Set.Icc 1 L ∧ n ∉ upper}
