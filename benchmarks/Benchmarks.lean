import FutureProof
open FutureProof
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem independentWork : True := proof {
  solve branch0 : (List.range 8000).length equals 8000 from (by decide +kernel);
  solve branch1 : (List.range 8257).length equals 8257 from (by decide +kernel);
  solve branch2 : (List.range 8514).length equals 8514 from (by decide +kernel);
  solve branch3 : (List.range 8771).length equals 8771 from (by decide +kernel);
  solve branch4 : (List.range 9028).length equals 9028 from (by decide +kernel);
  solve branch5 : (List.range 9285).length equals 9285 from (by decide +kernel);
  solve branch6 : (List.range 9542).length equals 9542 from (by decide +kernel);
  solve branch7 : (List.range 9799).length equals 9799 from (by decide +kernel);
  return True.intro;
}
