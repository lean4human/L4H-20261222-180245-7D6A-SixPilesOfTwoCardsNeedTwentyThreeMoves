import Target
import VectorReplay

def sixWitness : List Nat := [4, 3, 4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 0, 1, 2, 3, 4, 0, 1, 2, 3, 2, 4]

theorem sixWitnessCheck : wpVTrace (wpVStart 6) sixWitness = some (wpVGoal 6) := by
  decide +kernel

theorem sixUpper : pileSolvable 6 23 :=
  wpVSolvable sixWitness sixWitnessCheck
