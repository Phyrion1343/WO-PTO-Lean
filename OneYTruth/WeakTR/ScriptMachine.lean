import OneYTruth.WeakTR.ScriptTree

/-! The state of a numerical node is exactly the actual list of values after its finite history. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


noncomputable def state (m i : ℕ) :=
  (Chart.run (some (term m).val.values) (path m i)).getD []

def test (a b i : ℕ) := (decode (α:=List ℕ) b).isSome = true ∧
  Chart.advance (decode (α:=List ℕ) a) i = decode (α:=List ℕ) b

def move (a b : ℕ) := ∃ i, test a b i

theorem encoded (a b : List ℕ) :
    move (encode a) (encode b) ↔ ∃ i, Chart.advance (some a) i = some b := by
  simp [move,test]

theorem done (m i : ℕ) :
    Chart.run (some (term m).val.values) (path m i) = some (state m i) := by
  have h := (Chart.run_ok _ _).mpr (valid m i)
  unfold state
  cases e : Chart.run _ _ with
  | none => rw [e] at h; contradiction
  | some a => rfl

theorem grow {v : List ℕ} (h : Chart.advance (some (state m p)) i = some v) :
    ∃ q, Child m p q ∧ state m q = v := by
  let t := path m p ++ [i]
  have a : Chart.run (some (term m).val.values) t = some v := by
    unfold t Chart.run
    rw [List.foldl_append]
    change Chart.advance (Chart.run _ _) _ = _
    rw [done,h]
  have k : History.tree.valid (term m).val t := (Chart.run_ok _ _).mp (by rw [a]; rfl)
  let q := History.write m ⟨t,k⟩
  have e : path m q = t := by simp [q,path,History.read_write]
  refine ⟨q,⟨i,e⟩,?_⟩
  have r := done m q
  rw [e,a] at r
  exact (Option.some.inj r).symm

noncomputable def machine (m : ℕ) : Geo.Machine ℕ where
  toTree := scripts m
  start _ := encode (term m).val.values
  state i := encode (state m i)
  step := move
  begin_at _ := rfl
  sound := by
    intro p q h
    apply (encoded _ _).mpr
    obtain ⟨i,t⟩ := h
    refine ⟨i,?_⟩
    have r := done m q
    rw [t,Chart.run,List.foldl_append] at r
    rw [← done]
    exact r
  complete := by
    intro p z h
    obtain ⟨i,b,r⟩ := h
    rw [encodek] at r
    cases e : decode (α:=List ℕ) z with
    | none => rw [e] at b; contradiction
    | some v =>
      rw [e] at r
      obtain ⟨q,l,u⟩ := grow r
      exact ⟨q,l,(congrArg encode u).trans (by rw [← Denumerable.ofNat_of_decode e,Denumerable.encode_ofNat])⟩

#print axioms machine
end Script

end OneY.WeakTR
