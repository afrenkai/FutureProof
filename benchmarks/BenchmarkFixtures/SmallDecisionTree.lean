import Lean

namespace SmallTree

def decisionNode7 (input : Nat) : Nat := input + 1
def decisionNode8 (input : Nat) : Nat := input + 2
def decisionNode9 (input : Nat) : Nat := input + 3
def decisionNode10 (input : Nat) : Nat := input + 4
def decisionNode11 (input : Nat) : Nat := input + 5
def decisionNode12 (input : Nat) : Nat := input + 6
def decisionNode13 (input : Nat) : Nat := input + 7
def decisionNode14 (input : Nat) : Nat := input + 8
def decisionNode6 (input : Nat) : Nat := if input < 70 then decisionNode13 input else decisionNode14 input
def decisionNode5 (input : Nat) : Nat := if input < 60 then decisionNode11 input else decisionNode12 input
def decisionNode4 (input : Nat) : Nat := if input < 50 then decisionNode9 input else decisionNode10 input
def decisionNode3 (input : Nat) : Nat := if input < 40 then decisionNode7 input else decisionNode8 input
def decisionNode2 (input : Nat) : Nat := if input < 30 then decisionNode5 input else decisionNode6 input
def decisionNode1 (input : Nat) : Nat := if input < 20 then decisionNode3 input else decisionNode4 input
def decisionNode0 (input : Nat) : Nat := if input < 10 then decisionNode1 input else decisionNode2 input

end SmallTree
